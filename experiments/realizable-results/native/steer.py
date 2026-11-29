"""Realizability by steering: run all native checks and print a Markdown report.

Usage: python3 steer.py > report.md   (run from this directory)

The run is deterministic: items 1, 2, 4 and 5 are exhaustive over the small
tables, and the sampled tables and the large sort use the fixed seed
`SEED`. See RESULTS.md for a recorded run and its findings.
"""
from __future__ import annotations

import sys
import time
from collections.abc import Iterable

from extra_checks import HAND_PROBE_SQL, LARGE_ROWS, hand_probe, large_sort
from fragment import SHAPES, TABLES
from fragment_run import agreement, realizability, run_fragment, sampled_cases
from indexed import query_plans, run_indexed
from slack import PROBES, first_unrealized, realized_set
from sqlite_cli import VERSIONS, find_binary
from steering import run_steering

SEED = 20261129
SAMPLED = sampled_cases(SEED, table_count=20, row_count=10, orders_per_table=40)


def table(header: Iterable[str], rows: Iterable[Iterable[object]]) -> str:
    """A Markdown table."""
    head = list(header)
    lines = ["| " + " | ".join(head) + " |", "|" + "---|" * len(head)]
    lines += ["| " + " | ".join(str(cell).replace("|", "\\|") for cell in row) + " |" for row in rows]
    return "\n".join(lines) + "\n"


def item_one_and_two() -> str:
    """Items 1 and 2: exact agreement and realized sets on rowid tables without indexes."""
    native = {version: run_fragment(version, SHAPES) for version in VERSIONS}
    sampled = {version: run_fragment(version, SHAPES, cases=SAMPLED) for version in VERSIONS}
    out = ["### Item 1: exact agreement with the list evaluator\n\n",
           f"Tables (x, k, g, c): {dict(TABLES)}\n\n",
           "Exhaustive: every stored order of A3, B4, C5, D6 (6+24+120+720 = 870 cases per shape).\n\n"]
    rows, mismatches = [], []
    for shape in SHAPES:
        cells = [shape.name, f"`{shape.sql}`"]
        for version in VERSIONS:
            exhaustive = agreement(shape.name, shape.reference, native[version])
            random_part = agreement(shape.name, shape.reference, sampled[version], SAMPLED)
            cells.append(f"{exhaustive.matches}/{exhaustive.cases}, {random_part.matches}/{random_part.cases}")
            for summary in (exhaustive, random_part):
                if summary.first_mismatch:
                    mismatches.append(f"- {version} {shape.name}: {summary.first_mismatch}")
            for variant_name, evaluator in shape.variants.items():
                variant = agreement(shape.name, evaluator, native[version])
                mismatches.append(f"- variant `{variant_name}`, {version} {shape.name}: "
                                  f"{variant.matches}/{variant.cases} match; first: {variant.first_mismatch}")
        rows.append(cells)
    out.append("Cells: exhaustive matches/cases, sampled matches/cases "
               f"(20 seeded random tables of 10 rows, 40 random stored orders each, seed {SEED}).\n\n")
    out.append(table(["shape", "SQL"] + list(VERSIONS), rows))
    out.append("\nMismatches of the evaluator, and variant evaluators:\n\n" + ("\n".join(mismatches) or "- none") + "\n")
    out.append("\n## Item 2: realized set over all stored orders versus the bag meaning\n\n"
               "Sizes are summed over the four tables. `perm` = bag meaning from its definition, "
               "`eval` = evaluator outputs over all stored orders, `native` = native outputs over all stored "
               "orders (same for every version unless marked). `tables equal` = tables where native = perm.\n\n")
    rows = []
    for shape in SHAPES:
        for label, permitted in [("bag meaning", None)] + list(shape.other_permitted.items()):
            per_version = {version: [realizability(shape, name, native[version], permitted) for name in TABLES]
                           for version in VERSIONS}
            first = per_version[VERSIONS[0]]
            native_sizes = {version: sum(item.realized for item in items) for version, items in per_version.items()}
            equal = {version: sum(item.realized_equals_permitted for item in items)
                     for version, items in per_version.items()}
            missing = next((f"{name}: {item.unrealized_example}" for name, item in zip(TABLES, first)
                            if item.unrealized_example), "")
            outside = next((f"{name}: {item.outside_permitted_example}" for name, item in zip(TABLES, first)
                            if item.outside_permitted_example), "")
            rows.append([shape.name, label, sum(item.permitted for item in first),
                         sum(item.evaluator_set for item in first),
                         sum(item.permitted_equals_evaluator_set for item in first),
                         compact(native_sizes), compact(equal),
                         missing or "-", outside or "-"])
    out.append(table(["shape", "permitted set", "perm", "eval", "tables perm = eval", "native", "tables equal",
                      "permitted, not realized", "realized, not permitted"], rows))
    same = all(native[version] == native[VERSIONS[0]] for version in VERSIONS) and \
        all(sampled[version] == sampled[VERSIONS[0]] for version in VERSIONS)
    out.append(f"\nNative outputs identical across the three versions (items 1, 2): {same}\n")
    return "".join(out)


def compact(per_version: dict[str, object]) -> str:
    """One value if all versions agree, else `version: value` pairs."""
    values = list(per_version.values())
    return str(values[0]) if all(value == values[0] for value in values) else \
        ", ".join(f"{version}: {value}" for version, value in per_version.items())


def extra() -> str:
    """The hand probe and the large-sort check."""
    probe = {version: hand_probe(version) for version in VERSIONS}
    large = {version: large_sort(version) for version in VERSIONS}
    rows = [[setting] + [f"asc {large[v][setting][0]}, desc {large[v][setting][1]}" for v in VERSIONS]
            for setting in large[VERSIONS[0]]]
    return ("### Hand probe and large sort\n\n"
            f"`{HAND_PROBE_SQL}` with d stored as 2,0,4,0,0,1,3,5,0,0: {compact(probe)}\n\n"
            f"Large sort: {LARGE_ROWS} rows, k in 0..3, seeded random stored order; "
            "native ORDER BY k / k DESC equals the stable sort of the stored order:\n\n"
            + table(["setting"] + list(VERSIONS), rows))


def item_three() -> str:
    """Item 3: slack sources."""
    rows = []
    for probe in PROBES:
        realized = {version: realized_set(version, probe) for version in VERSIONS}
        base = realized[VERSIONS[0]]
        sorted_first = sum(1 for output in base if [int(line.split(",")[0]) for line in output]
                           == sorted(int(line.split(",")[0]) for line in output))
        rows.append([probe.name, f"`{probe.sql}`", probe.index_ddl.strip() or "-", probe.permitted_size,
                     compact({v: len(r) for v, r in realized.items()}),
                     all(r == base for r in realized.values()), sorted_first,
                     sorted(base)[0] if len(base) == 1 else "-", first_unrealized(probe, base)])
    return ("### Item 3: slack sources\n\nTables: a(v) = 1,2,3; b(w) = 10,20,30; g(k) = 1,2,2,3; "
            "every combination of stored orders. `perm` = bag model (any k rows of the input, any arrangement).\n\n"
            + table(["probe", "SQL", "index", "perm", "realized", "same in all versions",
                     "realized with first column sorted", "the one realized output",
                     "permitted, not realized"], rows))


def item_four() -> str:
    """Item 4: steering tables whose stored order is data."""
    results = {version: run_steering(version) for version in VERSIONS}
    rows, plans = [], []
    for key in results[VERSIONS[0]]:
        kind, count, method = key
        rows.append([kind, count, method, results[VERSIONS[0]][key].targets,
                     compact({v: r[key].full_realized for v, r in results.items()}),
                     compact({v: r[key].first_realized for v, r in results.items()}),
                     compact({v: r[key].reversed_realized for v, r in results.items()})])
        if count == 3 and method in ("index", "index+pad column NULL", "index+pad blob"):
            result = results[VERSIONS[0]][key]
            plans.append(f"- {kind}, {method}: success {result.success_plan or '-'}; "
                         f"failure {result.failure_plan or '-'}")
    return ("### Item 4: tables whose stored order is data\n\n"
            "Rows id = 1..n, x = 10*id, s = rank of the row in the target. Queries `SELECT x FROM p` "
            "(full) and `SELECT x FROM p LIMIT 1` (first). Targets = all n! permutations.\n\n"
            + table(["table", "n", "method", "targets", "full realized", "first realized",
                     "full = reversed target"], rows)
            + f"\nEXPLAIN QUERY PLAN of `SELECT x FROM p` ({VERSIONS[0]}):\n\n" + "\n".join(plans) + "\n")


def item_five() -> str:
    """Item 5: an index on the ORDER BY column of a plain rowid table."""
    results = {version: run_indexed(version) for version in VERSIONS}
    rows, mismatches = [], []
    for number, base in enumerate(results[VERSIONS[0]]):
        per = {v: r[number] for v, r in results.items()}
        rows.append([base.index_name, base.shape_name,
                     compact({v: f"{r.with_evaluator.matches}/{r.with_evaluator.cases}" for v, r in per.items()}),
                     compact({v: r.with_index_order.matches for v, r in per.items()}),
                     base.permitted_total, compact({v: r.realized_total for v, r in per.items()}),
                     compact({v: r.tables_realizing_all for v, r in per.items()})])
        if base.with_evaluator.first_mismatch:
            mismatches.append(f"- {base.index_name}, {base.shape_name}: {base.with_evaluator.first_mismatch}")
    plans = {version: query_plans(version) for version in VERSIONS}
    plan_rows = [[index_name, shape_name, compact({v: p[(index_name, shape_name)] for v, p in plans.items()})]
                 for index_name, shape_name in plans[VERSIONS[0]]]
    return ("### Item 5: an index on the ORDER BY column\n\n"
            "`evaluator` = list evaluator on stored order; `index order` = variant (index order, ties by rowid, "
            "reversed for DESC). perm/realized summed over the four tables; `tables equal` of 4.\n\n"
            + table(["index", "shape", "evaluator", "index order", "perm", "realized", "tables equal"], rows)
            + f"\nFirst mismatches with the evaluator ({VERSIONS[0]}):\n\n" + "\n".join(mismatches) + "\n\n"
            + table(["index", "shape", "EXPLAIN QUERY PLAN"], plan_rows))


def main() -> None:
    """Run every item and print the report with the runtime."""
    started = time.monotonic()
    paths = "\n".join(f"- {version}: `{find_binary(version)}`" for version in VERSIONS)
    sections = [extra(), item_one_and_two(), item_three(), item_four(), item_five()]
    print(f"## Native run\n\nCommand: `python3 steer.py` (in this directory)\n\nBinaries:\n\n{paths}\n")
    print("\n".join(sections))
    print(f"Runtime: {time.monotonic() - started:.1f} s")
    sys.stdout.flush()


if __name__ == "__main__":
    main()
