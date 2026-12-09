"""Pilot P1b for the review of ADR 0036: how much of each concept is there by choice.

For each authored declaration this compares the concept that the audit gives it with the lowest
concept that its references allow (the anchors of the audit stay pinned; every other seed is the
bottom concept). A declaration with slack is in its concept because of the folder rule or the
default seed, not because a reference forces it there.

    python3 p1b_partition_slack.py AUDIT_DIR DEPS_JSON > raw/p1b-partition-slack.txt
"""

from collections import Counter
from pathlib import Path
import json
import sys


def main(audit_dir: str, deps_path: str) -> None:
    """Print the dependency-slack report comparing assigned strata with lowest permitted strata."""
    sys.path.insert(0, audit_dir)
    sys.setrecursionlimit(300000)
    import concept_strata as strata
    target_mod = strata if hasattr(strata, "partition_declarations") else __import__("partition_diagnostics")
    partition_fn = target_mod.partition_declarations
    raw = json.loads(Path(deps_path).read_text())
    decls = {d["name"]: d for d in raw["declarations"] if not strata.is_example_module(d["module"])}
    adj = {n: sorted({r for r in (*d["typeReferences"], *d["bodyReferences"]) if r in decls and r != n})
           for n, d in decls.items()}
    level = partition_fn(decls, adj)
    seed = target_mod.natural_seed
    target_mod.natural_seed = lambda name, module, kind="definition": (
        strata.DOMAIN_ANCHORS.get(name, 11 if module in strata.CODEC_MODULES else 1))
    lowest = partition_fn(decls, adj)
    target_mod.natural_seed = seed
    authored = [n for n, d in decls.items() if not d["internal"]]
    name = strata.CONCEPTS
    print(f"{'concept':14}{'audit':>7}{'forced':>8}{'by choice':>10}{'lowest possible':>17}")
    low_count = Counter(lowest[n] for n in authored)
    for c in range(1, 12):
        here = [n for n in authored if level[n] == c]
        forced = sum(1 for n in here if lowest[n] == c)
        print(f"{name[c]:14}{len(here):>7}{forced:>8}{len(here) - forced:>10}{low_count[c]:>17}")
    free = [n for n in authored if lowest[n] < level[n]]
    print(f"authored declarations above their lowest possible concept: {len(free)} of {len(authored)} "
          f"({100 * len(free) / len(authored):.1f}%)")
    print("\nlargest groups (lowest possible -> audit: declarations)")
    for (a, b), count in Counter((lowest[n], level[n]) for n in free).most_common(12):
        print(f"  {name[a]:12} -> {name[b]:12} {count}")
    print("\ndeclarations in Execution that reference nothing above Values, by current folder")
    low = Counter(".".join(decls[n]["module"].removeprefix("Belay.Sqlite.Model.").split(".")[:2])
                  for n in authored if level[n] == 10 and lowest[n] <= 3)
    for folder, count in low.most_common(8):
        print(f"  {folder:34}{count}")


if __name__ == "__main__":
    main(*sys.argv[1:])
