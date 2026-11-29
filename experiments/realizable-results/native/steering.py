"""Item 4: steer the scan order of a table whose stored order is data.

For `p(id INTEGER PRIMARY KEY, x)` (rowid table) and the same table
`WITHOUT ROWID`, the key fixes the stored order. The probe adds a column `s`
holding the target rank, optionally an index on `(s, x)`, a wide padding
column, `ANALYZE` and `PRAGMA reverse_unordered_selects`, and checks whether
the unchanged queries `SELECT x FROM p` and `SELECT x FROM p LIMIT 1` return
the target permutation (its first element for LIMIT 1).
"""
from __future__ import annotations

import itertools
from dataclasses import dataclass

from sqlite_cli import marker, run_labelled_script

FULL_QUERY = "SELECT x FROM p"
FIRST_QUERY = "SELECT x FROM p LIMIT 1"


@dataclass(frozen=True)
class SteeringMethod:
    """One way to prepare the table; the query text never changes."""

    name: str
    index: bool
    padding: str  # "none", "null" (column declared, NULL values) or "blob" (zeroblob(2000))
    analyze: bool
    reverse: bool


METHODS: list[SteeringMethod] = [
    SteeringMethod("plain", False, "none", False, False),
    SteeringMethod("reverse pragma", False, "none", False, True),
    SteeringMethod("index", True, "none", False, False),
    SteeringMethod("index+ANALYZE", True, "none", True, False),
    SteeringMethod("index+pad column NULL", True, "null", False, False),
    SteeringMethod("index+pad blob", True, "blob", False, False),
    SteeringMethod("index+pad blob+ANALYZE", True, "blob", True, False),
    SteeringMethod("index+pad blob+reverse", True, "blob", False, True),
    SteeringMethod("index+reverse", True, "none", False, True),
]
KINDS: tuple[str, ...] = ("rowid", "without rowid")
ROW_COUNTS: tuple[int, ...] = (3, 4)


def setup_sql(kind: str, method: SteeringMethod, target: tuple[int, ...]) -> str:
    """Fresh table with rows id = 1..n, x = 10*id, s = rank of the row in `target`."""
    pad_column = "" if method.padding == "none" else ", pad BLOB"
    suffix = " WITHOUT ROWID" if kind == "without rowid" else ""
    lines = ["DROP TABLE IF EXISTS p;\n",
             f"CREATE TABLE p(id INTEGER PRIMARY KEY, x INTEGER, s INTEGER{pad_column}){suffix};\n"]
    rank = {row_index: place for place, row_index in enumerate(target)}
    for row_index in range(len(target)):
        pad_value = {"none": "", "null": ", NULL", "blob": ", zeroblob(2000)"}[method.padding]
        lines.append(f"INSERT INTO p(id, x, s{', pad' if pad_column else ''}) "
                     f"VALUES ({row_index + 1}, {10 * (row_index + 1)}, {rank[row_index]}{pad_value});\n")
    if method.index:
        lines.append("CREATE INDEX p_s_x ON p(s, x);\n")
    if method.analyze:
        lines.append("ANALYZE;\n")
    lines.append(f"PRAGMA reverse_unordered_selects = {1 if method.reverse else 0};\n")
    return "".join(lines)


@dataclass
class SteeringResult:
    """Counts of realized targets for one version, kind, row count and method."""

    targets: int = 0
    full_realized: int = 0
    first_realized: int = 0
    reversed_realized: int = 0
    success_plan: str = ""
    failure_plan: str = ""


def run_steering(version: str) -> dict[tuple[str, int, str], SteeringResult]:
    """Run every method on every target permutation; one shell for the version."""
    script: list[str] = []
    cases: list[tuple[str, int, SteeringMethod, tuple[int, ...]]] = []
    for kind, row_count, method in itertools.product(KINDS, ROW_COUNTS, METHODS):
        for target in itertools.permutations(range(row_count)):
            label = str(len(cases))
            cases.append((kind, row_count, method, target))
            script.append(setup_sql(kind, method, target))
            script.append(marker(label + "|full") + FULL_QUERY + ";\n")
            script.append(marker(label + "|first") + FIRST_QUERY + ";\n")
            script.append(marker(label + "|plan") + "EXPLAIN QUERY PLAN " + FULL_QUERY + ";\n")
    output = run_labelled_script(version, "".join(script))
    results: dict[tuple[str, int, str], SteeringResult] = {}
    for number, (kind, row_count, method, target) in enumerate(cases):
        result = results.setdefault((kind, row_count, method.name), SteeringResult())
        wanted = [str(10 * (row_index + 1)) for row_index in target]
        plan = " / ".join(line.strip() for line in output[f"{number}|plan"])
        result.targets += 1
        if output[f"{number}|full"] == wanted:
            result.full_realized += 1
            result.success_plan = result.success_plan or f"target {list(target)}: {plan}"
        else:
            result.failure_plan = result.failure_plan or f"target {list(target)}: {plan}"
        if output[f"{number}|full"] == wanted[::-1]:
            result.reversed_realized += 1
        if output[f"{number}|first"] == wanted[:1]:
            result.first_realized += 1
    return results
