"""Run item 6 (nested subquery with LIMIT under an outer ORDER BY) and report it.

Every shape and variation of `nested_limit` runs on every stored order of
the four fragment tables, in each version. The report gives the matches with
both evaluators, the realized set next to the bag meaning, and the plan and
output of each query on the smallest counterexample: `t(x INTEGER)` with the
rows stored as 3, 2, 1.
"""
from __future__ import annotations

from fragment import TABLES, Output, Shape
from fragment_run import AgreementSummary, CaseKey, agreement, realizability, run_fragment
from markdown import compact, table
from nested_limit import FLATTENED, SHAPES, VARIATIONS
from sqlite_cli import VERSIONS, marker, run_labelled_script

NativeRuns = dict[str, dict[CaseKey, Output]]
COUNTEREXAMPLE_SETUP = "CREATE TABLE t(x INTEGER);\nINSERT INTO t(rowid, x) VALUES (1, 3), (2, 2), (3, 1);\n"


def matches(summary: AgreementSummary) -> str:
    """`matches/cases` of one agreement summary."""
    return f"{summary.matches}/{summary.cases}"


def agreement_cells(shape: Shape, native: NativeRuns) -> list[str]:
    """Matches with the composed evaluator and with the flattened form, per version."""
    return [compact({v: matches(agreement(shape.name, shape.reference, n)) for v, n in native.items()}),
            compact({v: matches(agreement(shape.name, shape.variants[FLATTENED], n)) for v, n in native.items()})]


def set_cells(shape: Shape, native: NativeRuns) -> list[object]:
    """Permitted and realized sizes summed over the tables, and one example of each difference."""
    per_version = {v: [realizability(shape, name, n) for name in TABLES] for v, n in native.items()}
    first = per_version[VERSIONS[0]]
    missing = next((f"{name}: {item.unrealized_example}" for name, item in zip(TABLES, first)
                    if item.unrealized_example), "-")
    outside = next((f"{name}: {item.outside_permitted_example}" for name, item in zip(TABLES, first)
                    if item.outside_permitted_example), "-")
    return [sum(item.permitted for item in first), sum(item.evaluator_set for item in first),
            compact({v: sum(item.realized for item in items) for v, items in per_version.items()}),
            compact({v: sum(item.realized_equals_permitted for item in items) for v, items in per_version.items()}),
            missing, outside]


def first_mismatches(shapes: list[Shape], native: NativeRuns) -> list[str]:
    """The first mismatch of each shape with the composed evaluator, in the first version."""
    lines = []
    for shape in shapes:
        summary = agreement(shape.name, shape.reference, native[VERSIONS[0]])
        if summary.first_mismatch:
            lines.append(f"- {shape.name}: {summary.first_mismatch}")
    return lines


def counterexample(version: str, shapes: list[Shape]) -> dict[str, tuple[str, str]]:
    """Output and EXPLAIN QUERY PLAN of every query on `t(x INTEGER)` stored as 3, 2, 1."""
    script = [COUNTEREXAMPLE_SETUP]
    for number, shape in enumerate(shapes):
        script.append(marker(f"out{number}") + shape.sql + ";\n")
        script.append(marker(f"plan{number}") + "EXPLAIN QUERY PLAN " + shape.sql + ";\n")
    output = run_labelled_script(version, "".join(script))
    return {shape.name: (" ".join(output[f"out{number}"]),
                         " / ".join(line.strip() for line in output[f"plan{number}"][1:]))
            for number, shape in enumerate(shapes)}


def item_six() -> str:
    """Item 6: the shapes, the variations, and the counterexample outputs and plans."""
    every = SHAPES + VARIATIONS
    native = {version: run_fragment(version, every) for version in VERSIONS}
    shape_rows = [[shape.name, f"`{shape.sql}`"] + agreement_cells(shape, native) + set_cells(shape, native)
                  for shape in SHAPES]
    variation_rows = [[shape.name, f"`{shape.sql}`"] + agreement_cells(shape, native) for shape in VARIATIONS]
    small = {version: counterexample(version, every) for version in VERSIONS}
    small_rows = [[shape.name, compact({v: s[shape.name][0] for v, s in small.items()}),
                   compact({v: s[shape.name][1] for v, s in small.items()})] for shape in every]
    same = all(native[version] == native[VERSIONS[0]] for version in VERSIONS)
    return ("### Item 6: nested subquery with LIMIT under an outer ORDER BY\n\n"
            "Every stored order of A3, B4, C5, D6 (870 cases per shape). `composed` = list evaluator, "
            f"inner block on the stored order, its list fed to the outer block; `{FLATTENED}` = both WHERE "
            "clauses, stable sort by the outer ORDER BY, DISTINCT, then the inner window, then the outer "
            "window. `perm` = bag meaning (inner block: any window of any arrangement; outer block filters "
            "and sorts that bag), `eval` = composed outputs over all stored orders, `realized` = native "
            "outputs over all stored orders; sizes summed over the four tables, `tables equal` of 4.\n\n"
            + table(["shape", "SQL", "composed", FLATTENED, "perm", "eval", "realized", "tables equal",
                     "permitted, not realized", "realized, not permitted"], shape_rows)
            + f"\nFirst mismatches with the composed evaluator ({VERSIONS[0]}):\n\n"
            + ("\n".join(first_mismatches(SHAPES, native)) or "- none") + "\n\n"
            "Variations of the outer query of `limit2-order` (inner block `SELECT x FROM t LIMIT 2`):\n\n"
            + table(["variation", "SQL", "composed", FLATTENED], variation_rows)
            + "\nOn `t(x INTEGER)` with rows stored as 3, 2, 1 (rowid 1, 2, 3): native output and "
            "EXPLAIN QUERY PLAN:\n\n" + table(["query", "native output", "EXPLAIN QUERY PLAN"], small_rows)
            + f"\nNative outputs identical across the three versions (item 6): {same}\n")
