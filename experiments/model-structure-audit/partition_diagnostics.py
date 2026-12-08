"""Diagnostic metrics for the 11-concept declaration partition: moves, slack, mixed files, and sizes."""

from __future__ import annotations

from collections import Counter, defaultdict
import math

from concept_strata import CODEC_MODULES, CONCEPTS, DOMAIN_ANCHORS, ExportedDecl, natural_seed
from graph_metrics import tarjan_sccs

MAX_CODE_LINES_PER_FILE = 350
"""Soft code-line limit per Lean file from ADR 0036 D1, used to lower-bound file counts per concept."""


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
        scc_lvl[sid] = max(floor_val, min(ceil_val, max(natural_seed(x, decls[x]["module"], decls[x]["kind"]) for x in comp)))
    return {n: scc_lvl[scc_of[n]] for n in decls}


def partition_moves(decls: dict[str, ExportedDecl], level: dict[str, int]) -> dict[str, object]:
    """Measure how many authored declarations move away from their explicit folder seed and how many
    source files span multiple target concepts."""
    authored = {n: d for n, d in decls.items() if not d["internal"]}
    lifted = lowered = 0
    move_counts: Counter[tuple[str, str]] = Counter()
    by_mod: dict[str, set[int]] = defaultdict(set)
    for name, decl in authored.items():
        seed = natural_seed(name, decl["module"], decl["kind"])
        assigned = level[name]
        by_mod[decl["module"]].add(assigned)
        if assigned > seed:
            lifted += 1
            move_counts[(CONCEPTS[seed], CONCEPTS[assigned])] += 1
        elif assigned < seed:
            lowered += 1
            move_counts[(CONCEPTS[seed], CONCEPTS[assigned])] += 1
    mixed = sum(1 for strata in by_mod.values() if len(strata) > 1)
    hist = Counter(len(strata) for strata in by_mod.values())
    return {
        "authoredDeclarations": len(authored),
        "movedAuthored": lifted + lowered,
        "movedPct": round(100.0 * (lifted + lowered) / max(len(authored), 1), 1),
        "liftedAuthored": lifted,
        "loweredAuthored": lowered,
        "largestMoves": [
            {"from": src, "to": dst, "count": cnt}
            for (src, dst), cnt in move_counts.most_common(10)
        ],
        "authoredSourceFiles": len(by_mod),
        "mixedSourceFiles": mixed,
        "mixedSourceFilesPct": round(100.0 * mixed / max(len(by_mod), 1), 1),
        "conceptsPerFileHistogram": {str(k): hist[k] for k in sorted(hist)},
    }


def partition_slack(
    decls: dict[str, ExportedDecl], adj: dict[str, list[str]], level: dict[str, int],
) -> dict[str, object]:
    """Measure how many authored declarations are placed above their lowest dependency-permitted stratum."""
    sccs = tarjan_sccs(list(decls), adj)
    scc_of = {member: sid for sid, comp in enumerate(sccs) for member in comp}
    low_scc: dict[int, int] = {}
    for sid, comp in enumerate(sccs):
        deps = [low_scc[scc_of[y]] for x in comp for y in adj[x] if scc_of[y] != sid]
        codecs = [11 for x in comp if decls[x]["module"] in CODEC_MODULES]
        low_scc[sid] = max([1, *(DOMAIN_ANCHORS.get(x, 1) for x in comp), *codecs, *deps])

    authored = {n: d for n, d in decls.items() if not d["internal"]}
    above = 0
    forced: Counter[int] = Counter()
    by_choice: Counter[int] = Counter()
    for name in authored:
        assigned = level[name]
        lowest = low_scc[scc_of[name]]
        if assigned > lowest:
            above += 1
            by_choice[assigned] += 1
        else:
            forced[assigned] += 1
    return {
        "aboveLowestAuthored": above,
        "aboveLowestPct": round(100.0 * above / max(len(authored), 1), 1),
        "byConcept": [
            {"concept": CONCEPTS[c], "forced": forced[c], "byChoice": by_choice[c]}
            for c in range(1, 12)
        ],
    }


def concept_code_sizes(
    decls: dict[str, ExportedDecl], level: dict[str, int], code_by_mod: dict[str, int],
) -> dict[int, dict[str, int]]:
    """Estimate code lines and minimum 350-line file count per concept by sharing each file's `scc`
    code lines proportionally across its authored declarations."""
    mod_total: Counter[str] = Counter()
    mod_concept: Counter[tuple[str, int]] = Counter()
    for name, decl in decls.items():
        if not decl["internal"]:
            mod_total[decl["module"]] += 1
            mod_concept[(decl["module"], level[name])] += 1
    raw_lines: dict[int, float] = defaultdict(float)
    for (mod, concept), count in mod_concept.items():
        raw_lines[concept] += code_by_mod.get(mod, 0) * (count / mod_total[mod])
    return {
        c: {
            "estimatedCodeLines": round(raw_lines[c]),
            "minFilesAt350": (
                math.ceil(raw_lines[c] / float(MAX_CODE_LINES_PER_FILE)) if raw_lines[c] > 0 else 0
            ),
        }
        for c in range(1, 12)
    }
