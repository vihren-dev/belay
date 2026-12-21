"""Verify the 11-concept declaration DAG and audit Classify-closure theorems.

Usage: python3 experiments/model-structure-audit/verify_concept_dag.py --deps PATH [--rev REVISION] [--out PATH]
"""

from __future__ import annotations

from collections import Counter, defaultdict
import json
from pathlib import Path
import re
import statistics
import sys

from concept_strata import CONCEPTS, DOMAIN_ANCHORS, ExportedDecl, ExportedModule, is_example_module
from graph_metrics import extract_revision_tree, lean_string_hash, scc_code_by_file, scc_totals
from partition_diagnostics import concept_code_sizes, partition_declarations, partition_moves, partition_slack

IMPORT_RE = re.compile(r"^\s*(?:public\s+)?(?:meta\s+)?import\s+(?:all\s+)?([\w.]+)", re.MULTILINE)
"""Header imports in `VerifierConformance` Lean source files."""
THEOREM_WORD_RE = re.compile(r"(?<![\w.'])theorem(?![\w'!?])")
"""Source token matching `theorem` declarations near a compiled selection range."""


def verify_exported_sources(exported_mods: list[ExportedModule], model_snap_base: Path) -> tuple[str, dict[str, Path]]:
    """Verify every exported `Belay.Sqlite.Model.*` `sourceHash` and file against `model_snap_base`."""
    paths: dict[str, Path] = {}
    compiled_roots: set[str] = set()
    for entry in exported_mods:
        mod, src = entry["name"], entry["source"]
        if mod.startswith("Belay.Sqlite.Model."):
            if src is None or not Path(src).is_file():
                raise FileNotFoundError(f"Compiled module {mod} has missing source {src}; re-export --deps.")
            src_path = Path(src)
            snap_file = model_snap_base / Path(*mod.split(".")).with_suffix(".lean")
            snap_bytes = snap_file.read_bytes() if snap_file.is_file() else None
            if snap_bytes is None or entry.get("sourceHash") != lean_string_hash(snap_bytes.decode("utf-8")):
                raise ValueError(f"Export-time sourceHash mismatch for {mod} against --rev; re-export --deps at --rev.")
            if src_path.read_bytes() != snap_bytes:
                raise ValueError(f"Compiled source mismatch for {mod} against selected --rev; re-export --deps at --rev.")
            paths[mod] = src_path
            compiled_roots.add(str(src_path.parents[len(mod.split(".")) - 1]))
    expected_mods = {
        ".".join(p.relative_to(model_snap_base).with_suffix("").parts)
        for p in (model_snap_base / "Belay/Sqlite/Model").rglob("*.lean")
    }
    if set(paths) != expected_mods or len(compiled_roots) != 1:
        raise ValueError("Compiled model module set does not match selected --rev; re-export --deps at --rev.")
    return next(iter(compiled_roots)), paths


def classify_closure(
    repo_root: Path, revision: str, exported_mods: list[ExportedModule],
) -> tuple[str, str, dict[str, Path], set[str]]:
    """Verify compiled model sources against `revision` and compute model modules in `Classify`'s closure."""
    imports = {m["name"]: m["imports"] for m in exported_mods if m["name"].startswith("Belay.Sqlite.Model.")}
    with extract_revision_tree(
        repo_root, revision, ("packages/belay-sqlite-model", "packages/verifier-conformance"),
    ) as (commit_id, snap):
        compiled_root, paths = verify_exported_sources(exported_mods, snap / "packages/belay-sqlite-model")
        vc_base = snap / "packages/verifier-conformance"
        for path in sorted((vc_base / "VerifierConformance").rglob("*.lean")):
            mod = ".".join(path.relative_to(vc_base).with_suffix("").parts)
            imports[mod] = IMPORT_RE.findall(path.read_text())
    seen, pending = set(), ["VerifierConformance.Tooling.Conformance.Classify"]
    while pending:
        cur = pending.pop()
        if cur not in seen:
            seen.add(cur)
            pending.extend(i for i in imports.get(cur, []) if i in imports)
    return commit_id, compiled_root, paths, {m for m in seen if m.startswith("Belay.Sqlite.Model.")}


def analyze_graph(repo_root: Path, deps_path: Path, revision: str) -> dict[str, object]:
    """Verify the 11-concept declaration partition, Classify closure theorems, and law fan-out."""
    sys.setrecursionlimit(300000)
    raw = json.loads(deps_path.read_text())
    exported_mods: list[ExportedModule] = raw["modules"]
    exported: list[ExportedDecl] = raw["declarations"]
    decls = {d["name"]: d for d in exported if not is_example_module(d["module"])}
    adj = {
        n: sorted({r for r in (*d["typeReferences"], *d["bodyReferences"]) if r in decls and r != n})
        for n, d in decls.items()
    }
    level = partition_declarations(decls, adj)
    commit_id, compiled_root, paths, model_cl = classify_closure(repo_root, revision, exported_mods)
    non_ex = [m for m in sorted(paths) if m.startswith("Belay.Sqlite.Model.") and not is_example_module(m)]

    src_thms = {
        n for n, d in decls.items()
        if d["kind"] == "theorem" and d["selection"] is not None and d["module"] in paths
        and THEOREM_WORD_RE.search("\n".join(
            paths[d["module"]].read_text().splitlines()[max(0, d["selection"][0] - 2): d["selection"][0] + 2]
        ))
    }
    exec_reach = {n for n, d in decls.items() if d["module"] in model_cl and d["kind"] != "theorem"}
    queue = list(exec_reach)
    while queue:
        for nxt in adj[queue.pop()]:
            if nxt not in exec_reach:
                exec_reach.add(nxt)
                queue.append(nxt)

    req_thms = sorted(n for n in src_thms if n in exec_reach)
    unreq = [
        n for n in src_thms if decls[n]["module"] in model_cl and n not in exec_reach
        and not decls[n]["module"].startswith("Belay.Sqlite.Model.Bags.")
        and decls[n]["module"] != "Belay.Sqlite.Model.Certificates.Certainty"
    ]
    def_mods = {d["module"] for d in decls.values() if not d["internal"] and d["kind"] != "theorem"}
    unreq_mods = {decls[n]["module"] for n in unreq}
    thm_only_mods = sorted(unreq_mods - def_mods)
    thm_consumers: dict[str, set[str]] = defaultdict(set)
    concept_consumers: dict[int, set[str]] = defaultdict(set)
    law_consumers: dict[int, set[str]] = defaultdict(set)
    for u, d in decls.items():
        for v in adj[u]:
            if v in src_thms and decls[v]["module"] != d["module"]:
                thm_consumers[decls[v]["module"]].add(d["module"])
            if level[v] != level[u]:
                concept_consumers[level[v]].add(d["module"])
                if v in src_thms:
                    law_consumers[level[v]].add(d["module"])
    fanouts = [len(thm_consumers[m]) for m in {decls[n]["module"] for n in src_thms}]
    code_by_path = scc_code_by_file([paths[m] for m in non_ex])
    sizes = concept_code_sizes(decls, level, {m: code_by_path[str(paths[m].resolve())] for m in non_ex})
    return {
        "revision": commit_id,
        "compiledModelRoot": compiled_root,
        "nonExampleModelScc": scc_totals([paths[m] for m in non_ex]),
        "classifyModelClosureScc": scc_totals([paths[m] for m in non_ex if m in model_cl]),
        "outsideClassifyModelScc": scc_totals([paths[m] for m in non_ex if m not in model_cl]),
        "nonExampleKernelDeclarations": len(decls),
        "nonExampleUserDeclarations": sum(1 for d in decls.values() if not d["internal"]),
        "sourceWrittenTheorems": len(src_thms),
        "upwardDeclarationEdges": sum(1 for u in decls for v in adj[u] if level[v] > level[u]),
        "anchorShifts": [k for k, lvl in DOMAIN_ANCHORS.items() if k in decls and level[k] != lvl],
        "partitionMoves": partition_moves(decls, level),
        "partitionSlack": partition_slack(decls, adj, level),
        "concepts": [
            {
                "index": c, "name": CONCEPTS[c],
                "kernelDeclarations": sum(1 for u in decls if level[u] == c),
                "userDeclarations": sum(1 for u, d in decls.items() if level[u] == c and not d["internal"]),
                "estimatedCodeLines": sizes[c]["estimatedCodeLines"],
                "minFilesAt350": sizes[c]["minFilesAt350"],
                "referencedConcepts": [
                    CONCEPTS[cv] for cv in range(1, c)
                    if any(level[u] == c and level[v] == cv for u in decls for v in adj[u])
                ],
                "crossConceptModelConsumers": len(concept_consumers[c]),
                "crossConceptLawConsumers": len(law_consumers[c]),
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
            "standaloneUnreferencedOutsideBagsAndCertainty": len(unreq),
            "standaloneUnreferencedModulesOutsideBagsAndCertainty": len(unreq_mods),
            "standaloneTheoremOnlyModules": thm_only_mods,
            "standaloneTheoremOnlyTheorems": sum(1 for n in unreq if decls[n]["module"] in thm_only_mods),
            "standaloneMixedModulesCount": len(unreq_mods - set(thm_only_mods)),
            "standaloneMixedTheorems": sum(1 for n in unreq if decls[n]["module"] not in thm_only_mods),
            "standaloneByTeam": dict(Counter(
                ".".join(decls[n]["module"].removeprefix("Belay.Sqlite.Model.").split(".")[:2]) for n in unreq
            ).most_common()),
        },
        "lawModuleFanout": {
            "lawModulesCount": len(fanouts),
            "directExternalConsumersMedian": statistics.median(fanouts),
            "directExternalConsumersMax": max(fanouts),
        },
    }


def main(arguments: list[str]) -> int:
    """Run the concept-DAG and Classify-theorem check and emit JSON."""
    opts = {arguments[i]: arguments[i + 1] for i in range(0, len(arguments) - 1, 2) if arguments[i].startswith("--")}
    if "--deps" not in opts:
        sys.stderr.write("Missing --deps PATH; export compiled dependencies with tools/theorem_dependency_exporter.lean first.\n")
        return 2
    rendered = json.dumps(analyze_graph(Path(__file__).resolve().parents[2], Path(opts["--deps"]), opts.get("--rev", "@-")), indent=2, sort_keys=True) + "\n"
    if "--out" in opts:
        Path(opts["--out"]).parent.mkdir(parents=True, exist_ok=True)
        Path(opts["--out"]).write_text(rendered)
    else:
        sys.stdout.write(rendered)
    return 0


if __name__ == "__main__":
    raise SystemExit(main(sys.argv[1:]))
