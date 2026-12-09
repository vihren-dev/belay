"""Pilot P1 for the review of ADR 0036: how far the audited partition moves declarations.

`verify_concept_dag.py` of the audit puts each declaration at least as high as everything it
references, so its result has no upward edge by construction. This script reports what that
result hides: how many declarations land above or below the concept that their current folder
suggests (`natural_seed`), how many source files hold declarations of more than one concept, and
about how many code lines each concept gets.

    python3 p1_partition_lifts.py AUDIT_DIR DEPS_JSON SOURCE_ROOT > raw/p1-partition-lifts.txt

AUDIT_DIR holds `concept_strata.py` of the audit, DEPS_JSON is the export of
`tools/theorem_dependency_exporter.lean`, SOURCE_ROOT is the model package at the same revision.
"""

from collections import Counter, defaultdict
from pathlib import Path
import json
import subprocess
import sys

SCC = ["scc", "--no-gitignore", "--no-ignore", "--no-scc-ignore", "--by-file", "--format", "json"]
"""Command flags for per-file `scc` JSON line counting without ignore filtering."""
SCC_TIMEOUT_SECONDS = 120
"""Timeout in seconds for invoking `scc` across model source files."""


def code_lines(paths: list[Path]) -> dict[Path, int]:
    """Return the `scc` code lines of each file."""
    out = subprocess.run(
        [*SCC, *map(str, paths)], check=True, capture_output=True, text=True, timeout=SCC_TIMEOUT_SECONDS,
    ).stdout
    return {Path(row["Location"]).resolve(): int(row["Code"])
            for language in json.loads(out) for row in language["Files"]}


def main(audit_dir: str, deps_path: str, source_root: str) -> None:
    """Print the partition lift, mixed-file, and concept code-line report."""
    sys.path.insert(0, audit_dir)
    sys.setrecursionlimit(300000)
    import concept_strata as strata
    partition_fn = getattr(strata, "partition_declarations", None)
    if partition_fn is None:
        from partition_diagnostics import partition_declarations as partition_fn
    raw = json.loads(Path(deps_path).read_text())
    decls = {d["name"]: d for d in raw["declarations"] if not strata.is_example_module(d["module"])}
    adj = {n: sorted({r for r in (*d["typeReferences"], *d["bodyReferences"]) if r in decls and r != n})
           for n, d in decls.items()}
    level = partition_fn(decls, adj)
    seed = {n: strata.natural_seed(n, d["module"], d["kind"]) for n, d in decls.items()}
    authored = [n for n, d in decls.items() if not d["internal"]]
    name = strata.CONCEPTS
    print(f"declarations: {len(decls)} kernel, {len(authored)} authored (not internal)")
    print("\n## authored declarations by concept, and where their folder seed put them")
    print(f"{'concept':14}{'total':>7}{'same':>7}{'lifted':>8}{'lowered':>8}{'theorems':>9}{'thm lifted':>11}")
    for c in range(1, 12):
        here = [n for n in authored if level[n] == c]
        lifted = [n for n in here if seed[n] < c]
        lowered = [n for n in here if seed[n] > c]
        theorems = [n for n in here if decls[n]["kind"] == "theorem"]
        print(f"{name[c]:14}{len(here):>7}{len(here) - len(lifted) - len(lowered):>7}{len(lifted):>8}"
              f"{len(lowered):>8}{len(theorems):>9}{sum(1 for n in theorems if seed[n] < c):>11}")
    moved = [n for n in authored if level[n] != seed[n]]
    print(f"authored declarations away from their seed: {len(moved)} of {len(authored)} "
          f"({100 * len(moved) / len(authored):.1f}%); lifted {sum(1 for n in moved if level[n] > seed[n])}, "
          f"lowered {sum(1 for n in moved if level[n] < seed[n])}")
    print("\n## largest moves (seed concept -> result concept: authored declarations)")
    for (a, b), count in Counter((seed[n], level[n]) for n in moved).most_common(14):
        print(f"  {name[a]:12} -> {name[b]:12} {count}")
    print("\n## default seed: authored declarations whose folder matches no rule (seed Execution)")
    fallback: Counter[str] = Counter()
    for n in authored:
        rel = decls[n]["module"].removeprefix("Belay.Sqlite.Model.")
        if seed[n] == 10 and n not in strata.DOMAIN_ANCHORS:
            fallback[".".join(rel.split(".")[:2])] += 1
    for folder, count in fallback.most_common(12):
        print(f"  {folder:34}{count}")
    by_module: dict[str, Counter[int]] = defaultdict(Counter)
    for n in authored:
        by_module[decls[n]["module"]][level[n]] += 1
    split = {m: c for m, c in by_module.items() if len(c) > 1}
    print(f"\n## source files: {len(by_module)} with authored declarations; {len(split)} hold "
          f"declarations of more than one concept ({100 * len(split) / len(by_module):.1f}%)")
    print("  concepts in one file:", dict(sorted(Counter(len(c) for c in by_module.values()).items())))
    root = Path(source_root)
    paths = {m: (root / (m.replace(".", "/") + ".lean")).resolve() for m in by_module}
    lines = code_lines(list(paths.values()))
    per_concept: dict[int, float] = defaultdict(float)
    for m, counts in by_module.items():
        total = sum(counts.values())
        for c, count in counts.items():
            per_concept[c] += lines[paths[m]] * count / total
    print("\n## code lines by concept (file lines shared in proportion to authored declarations)")
    for c in range(1, 12):
        print(f"  {name[c]:14}{per_concept[c]:>9.0f}  at least {int(-(-per_concept[c] // 350))} files of 350 lines")
    print(f"  total {sum(per_concept.values()):.0f}")


if __name__ == "__main__":
    main(*sys.argv[1:])
