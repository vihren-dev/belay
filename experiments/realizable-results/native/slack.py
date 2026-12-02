"""Item 3: slack sources, where a bag model permits more than any stored order gives.

Each probe runs over every combination of stored orders of its tables and
compares the realized set with the set a bag model permits (any k rows of the
input, in any arrangement). These are expected to differ.
"""
from __future__ import annotations

import itertools
import math
from collections.abc import Sequence
from dataclasses import dataclass

from sqlite_cli import Value, insert_in_stored_order, marker, quote_row, run_labelled_script

Output = tuple[str, ...]


@dataclass(frozen=True)
class SlackProbe:
    """One slack query with its tables (name, single column, values) and setup."""

    name: str
    sql: str
    tables: tuple[tuple[str, str, tuple[Value, ...]], ...]
    permitted: Sequence[Output] | None  # None: too large to list
    permitted_size: int
    index_ddl: str = ""


def realized_set(version: str, probe: SlackProbe) -> set[Output]:
    """Run `probe.sql` for every combination of stored orders; collect the outputs."""
    script = [f"CREATE TABLE {name}({column});\n" for name, column, _ in probe.tables]
    script.append(probe.index_ddl)
    per_table = [list(itertools.permutations(range(len(values)))) for _, _, values in probe.tables]
    for case_number, orders in enumerate(itertools.product(*per_table)):
        for (name, column, values), order in zip(probe.tables, orders):
            script.append(f"DELETE FROM {name};\n")
            script.append(insert_in_stored_order(name, (column,), [(value,) for value in values], order))
        script.append(marker(str(case_number)) + probe.sql + ";\n")
    return {tuple(lines) for lines in run_labelled_script(version, "".join(script)).values()}


def first_unrealized(probe: SlackProbe, realized: set[Output]) -> str:
    """An example the bag model permits that no stored order gives."""
    if probe.permitted is not None:
        missing = sorted(set(probe.permitted) - realized)
        return str(list(missing[0])) if missing else ""
    pairs = [quote_row(pair) for pair in itertools.product(*(values for _, _, values in probe.tables))]
    for arrangement in itertools.permutations(pairs):
        if arrangement not in realized:
            return str(list(arrangement))
    return ""


def any_arrangement_of_sub_bags(rows: Sequence[str], size: int) -> list[Output]:
    """Bag model of `LIMIT size` over a bag without order: any `size` rows, any arrangement."""
    return sorted(set(itertools.permutations(rows, size)))


A_VALUES: tuple[Value, ...] = (1, 2, 3)
B_VALUES: tuple[Value, ...] = (10, 20, 30)
G_VALUES: tuple[Value, ...] = (1, 2, 2, 3)
JOIN_ROWS = [quote_row(pair) for pair in itertools.product(A_VALUES, B_VALUES)]

PROBES: list[SlackProbe] = [
    SlackProbe("join-limit", "SELECT * FROM a, b LIMIT 2",
               (("a", "v", A_VALUES), ("b", "w", B_VALUES)),
               any_arrangement_of_sub_bags(JOIN_ROWS, 2), len(any_arrangement_of_sub_bags(JOIN_ROWS, 2))),
    SlackProbe("group-limit", "SELECT k FROM g GROUP BY k LIMIT 1", (("g", "k", G_VALUES),),
               [(quote_row((value,)),) for value in sorted(set(G_VALUES))], len(set(G_VALUES))),
    SlackProbe("group-limit-desc-index", "SELECT k FROM g GROUP BY k LIMIT 1", (("g", "k", G_VALUES),),
               [(quote_row((value,)),) for value in sorted(set(G_VALUES))], len(set(G_VALUES)),
               index_ddl="CREATE INDEX g_k_desc ON g(k DESC);\n"),
    SlackProbe("subquery-order", "SELECT * FROM (SELECT * FROM a ORDER BY v)", (("a", "v", A_VALUES),),
               any_arrangement_of_sub_bags([quote_row((v,)) for v in A_VALUES], 3), math.factorial(3)),
    SlackProbe("subquery-order-join", "SELECT * FROM (SELECT v FROM a ORDER BY v), b",
               (("a", "v", A_VALUES), ("b", "w", B_VALUES)), None, math.factorial(9)),
]

