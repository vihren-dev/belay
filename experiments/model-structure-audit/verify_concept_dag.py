"""Verify the 11-concept declaration DAG and audit Classify-closure theorems.

Usage: python3 experiments/model-structure-audit/verify_concept_dag.py --deps PATH [--out PATH]
"""

from __future__ import annotations

from collections import Counter, defaultdict
import json
from pathlib import Path
import re
import statistics
import sys
from typing import TypedDict

from concept_strata import CODEC_MODULES, CONCEPTS, DOMAIN_ANCHORS, is_example_module, natural_seed
from graph_metrics import scc_totals, tarjan_sccs

IMPORT_RE = re.compile(r"^\s*(?:public\s+)?(?:meta\s+)?import\s+(?:all\s+)?([\w.]+)", re.MULTILINE)
"""Header imports across model and conformance Lean source files."""
THEOREM_WORD_RE = re.compile(r"(?<![\w.'])theorem(?![\w'!?])")
"""Source token matching `theorem` declarations near a compiled selection range."""


class ExportedDecl(TypedDict):
    """Fields exported per declaration by `tools/theorem_dependency_exporter.lean`."""

    name: str
    displayName: str
    module: str
    kind: str
    internal: bool
    selection: list[int] | None
    typeReferences: list[str]
    bodyReferences: list[str]


def classify_closure(root: Path) -> tuple[dict[str, Path], set[str]]:
    """Return all model/conformance module paths and the model modules in `Classify`'s closure."""
    paths: dict[str, Path] = {}
    imports: dict[str, list[str]] = {}
    for pkg, sub in (("packages/belay-sqlite-model", "Belay"), ("packages/verifier-conformance", "VerifierConformance")):
        base = root / pkg
        for path in sorted((base / sub).rglob("*.lean")):
            mod = ".".join(path.relative_to(base).with_suffix("").parts)
            paths[mod] = path
            imports[mod] = IMPORT_RE.findall(path.read_text())
    seen, pending = set(), ["VerifierConformance.Tooling.Conformance.Classify"]
    while pending:
        cur = pending.pop()
        if cur not in seen:
            seen.add(cur)
            pending.extend(i for i in imports.get(cur, []) if i in imports)
    return paths, {m for m in seen if m.startswith("Belay.Sqlite.Model.")}


def partition_declarations(decls: dict[str, ExportedDecl], adj: dict[str, list[str]]) -> dict[str, int]:
    """Assign each declaration SCC to one of the 11 concept strata and reject cross-concept cycles."""
    ceiling = {n: 11 for n in decls}
    for anchor, lvl in sorted(DOMAIN_ANCHORS.items(), key=lambda kv: kv[1]):
        if anchor in decls:
            ceiling[anchor] = min(ceiling[anchor], lvl)
            queue = [anchor]
            while queue:
                cur = queue.pop()
                for dep in adj[cur]:
                    if lvl < ceiling[dep]:
                        ceiling[dep] = lvl
                        queue.append(dep)

    sccs = tarjan_sccs(list(decls), adj)
    scc_of = {member: sid for sid, comp in enumerate(sccs) for member in comp}
    scc_lvl: dict[int, int] = {}
    for sid, comp in enumerate(sccs):
        ceil_val = min(ceiling[x] for x in comp)
        deps = [scc_lvl[scc_of[y]] for x in comp for y in adj[x] if scc_of[y] != sid]
        codecs = [11 for x in comp if decls[x]["module"] in CODEC_MODULES]
        floor_val = max([1, *(DOMAIN_ANCHORS.get(x, 1) for x in comp), *codecs, *deps])
        if floor_val > ceil_val:
            raise ValueError(f"Cross-concept cycle at {comp[0]}: floor {floor_val} > ceiling {ceil_val}; inspect its references.")
        scc_lvl[sid] = max(floor_val, min(ceil_val, max(natural_seed(x, decls[x]["module"]) for x in comp)))
    return {n: scc_lvl[scc_of[n]] for n in decls}


def analyze_graph(root: Path, deps_path: Path) -> dict[str, object]:
    """Verify the 11-concept declaration partition, Classify closure theorems, and law fan-out."""
    sys.setrecursionlimit(300000)
    exported: list[ExportedDecl] = json.loads(deps_path.read_text())["declarations"]
    decls = {d["name"]: d for d in exported if not is_example_module(d["module"])}
    adj = {
        n: sorted({r for r in (*d["typeReferences"], *d["bodyReferences"]) if r in decls and r != n})
        for n, d in decls.items()
    }
    level = partition_declarations(decls, adj)
    upward = sum(1 for u in decls for v in adj[u] if level[v] > level[u])
    shifts = [k for k, lvl in DOMAIN_ANCHORS.items() if k in decls and level[k] != lvl]

    paths, model_cl = classify_closure(root)
    non_ex_paths = [p for m, p in paths.items() if m.startswith("Belay.Sqlite.Model.") and not is_example_module(m)]
    cl_paths = [paths[m] for m in sorted(model_cl)]

    src_thms: set[str] = set()
    for n, d in decls.items():
        sel = d["selection"]
        if d["kind"] == "theorem" and sel is not None and d["module"] in paths:
            lines = paths[d["module"]].read_text().splitlines()
            if THEOREM_WORD_RE.search("\n".join(lines[max(0, sel[0] - 2): min(len(lines), sel[0] + 2)])):
                src_thms.add(n)

    exec_reach = {n for n, d in decls.items() if d["module"] in model_cl and d["kind"] != "theorem"}
    queue = list(exec_reach)
    while queue:
        cur = queue.pop()
        for nxt in adj[cur]:
            if nxt not in exec_reach:
                exec_reach.add(nxt)
                queue.append(nxt)

    req_thms = sorted(n for n in src_thms if n in exec_reach)
    unreq_non_bags = [
        n for n in src_thms if decls[n]["module"] in model_cl and n not in exec_reach
        and not decls[n]["module"].startswith("Belay.Sqlite.Model.Bags.")
        and decls[n]["module"] != "Belay.Sqlite.Model.Certificates.Certainty"
    ]
    thm_consumers: dict[str, set[str]] = defaultdict(set)
    concept_consumers: dict[int, set[str]] = defaultdict(set)
    for u, d in decls.items():
        for v in adj[u]:
            if v in src_thms and decls[v]["module"] != d["module"]:
                thm_consumers[decls[v]["module"]].add(d["module"])
            if level[v] != level[u]:
                concept_consumers[level[v]].add(d["module"])
    law_mods = {decls[n]["module"] for n in src_thms}
    fanouts = [len(thm_consumers[m]) for m in law_mods]

    return {
        "nonExampleModelScc": scc_totals(non_ex_paths),
        "classifyModelClosureScc": scc_totals(cl_paths),
        "nonExampleKernelDeclarations": len(decls),
        "nonExampleUserDeclarations": sum(1 for d in decls.values() if not d["internal"]),
        "sourceWrittenTheorems": len(src_thms),
        "upwardDeclarationEdges": upward,
        "anchorShifts": shifts,
        "concepts": [
            {
                "index": c, "name": CONCEPTS[c],
                "kernelDeclarations": sum(1 for u in decls if level[u] == c),
                "userDeclarations": sum(1 for u, d in decls.items() if level[u] == c and not d["internal"]),
                "referencedConcepts": [
                    CONCEPTS[cv] for cv in range(1, c)
                    if any(level[u] == c and level[v] == cv for u in decls for v in adj[u])
                ],
                "externalModuleConsumers": len(concept_consumers[c]),
            }
            for c in range(1, 12)
        ],
        "classifyClosureTheorems": {
            "baselineSourceTheoremsInClosureModules": sum(1 for n in src_thms if decls[n]["module"] in model_cl),
            "executableReferencedSourceTheorems": len(req_thms),
            "executableReferencedInBags": sum(1 for n in req_thms if decls[n]["module"].startswith("Belay.Sqlite.Model.Bags.")),
            "executableReferencedOutsideBags": [
                {"module": decls[n]["module"], "name": decls[n]["displayName"]}
                for n in req_thms if not decls[n]["module"].startswith("Belay.Sqlite.Model.Bags.")
            ],
            "standaloneUnreferencedOutsideBagsAndCertainty": len(unreq_non_bags),
            "standaloneUnreferencedModulesOutsideBagsAndCertainty": len({decls[n]["module"] for n in unreq_non_bags}),
            "standaloneByTeam": dict(Counter(
                ".".join(decls[n]["module"].removeprefix("Belay.Sqlite.Model.").split(".")[:2]) for n in unreq_non_bags
            ).most_common()),
        },
        "lawModuleFanout": {
            "lawModulesCount": len(law_mods),
            "directExternalConsumersMedian": statistics.median(fanouts),
            "directExternalConsumersMax": max(fanouts),
        },
    }


def main(arguments: list[str]) -> int:
    """Run the concept-DAG and Classify-theorem check and emit JSON."""
    options = {arguments[i]: arguments[i + 1] for i in range(0, len(arguments) - 1, 2) if arguments[i].startswith("--")}
    if "--deps" not in options:
        sys.stderr.write("Missing --deps PATH; export compiled dependencies with tools/theorem_dependency_exporter.lean first.\n")
        return 2
    report = analyze_graph(Path(__file__).resolve().parents[2], Path(options["--deps"]))
    rendered = json.dumps(report, indent=2, sort_keys=True) + "\n"
    if "--out" in options:
        out = Path(options["--out"])
        out.parent.mkdir(parents=True, exist_ok=True)
        out.write_text(rendered)
    else:
        sys.stdout.write(rendered)
    return 0


if __name__ == "__main__":
    raise SystemExit(main(sys.argv[1:]))
