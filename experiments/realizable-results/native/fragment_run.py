"""Run the fragment shapes for every stored order and compare (items 1 and 2).

For each test table and each permutation of its rows as stored order, one
shell process per version runs every shape. Item 1 compares each native list
with the list evaluator; item 2 compares the set of native lists over all
stored orders with the bag meaning and with the evaluator's own set.
"""
from __future__ import annotations

import itertools
import math
import random
from collections.abc import Sequence
from dataclasses import dataclass

from fragment import TABLE_COLUMNS, TABLE_DDL, TABLES, Evaluator, Output, PermittedSet, Shape
from reference import Row
from sqlite_cli import insert_in_stored_order, marker, run_labelled_script

CaseKey = tuple[str, tuple[int, ...], str]
Cases = dict[str, tuple[list[Row], list[tuple[int, ...]]]]


def stored_orders(row_count: int) -> list[tuple[int, ...]]:
    """Every stored order of a table: all permutations of its row indexes."""
    return list(itertools.permutations(range(row_count)))


def rows_in_order(rows: Sequence[Row], order: Sequence[int]) -> list[Row]:
    """The rows as a scan in stored order reads them."""
    return [rows[index] for index in order]


def exhaustive_cases() -> Cases:
    """The small test tables, each with every stored order."""
    return {name: (rows, stored_orders(len(rows))) for name, rows in TABLES.items()}


def sampled_cases(seed: int, table_count: int, row_count: int, orders_per_table: int) -> Cases:
    """Random larger tables (seeded) with distinct random stored orders, for agreement only.

    The orders of one table are distinct: a repeated order would repeat a
    marker label in the script and join two outputs into one.
    """
    if orders_per_table > math.factorial(row_count):
        raise ValueError(f"{row_count} rows have fewer than {orders_per_table} stored orders")
    generator = random.Random(seed)
    def value(top: int) -> int | None:
        """A random integer in 0..top, or NULL with probability 0.15."""
        return None if generator.random() < 0.15 else generator.randint(0, top)
    cases: Cases = {}
    for number in range(table_count):
        rows = [Row(value(5), value(2), value(2), generator.choice(["a", "A", "b", "B", "Ä", "ä", None]))
                for _ in range(row_count)]
        orders: dict[tuple[int, ...], None] = {}
        while len(orders) < orders_per_table:
            orders[tuple(generator.sample(range(row_count), row_count))] = None
        cases[f"R{row_count}-{number}"] = (rows, list(orders))
    return cases


def run_fragment(version: str, shapes: Sequence[Shape], extra_ddl: str = "",
                 cases: Cases | None = None) -> dict[CaseKey, Output]:
    """Run every shape on every listed stored order of every table in one shell."""
    script = [TABLE_DDL, extra_ddl]
    for table_name, (rows, orders) in (cases or exhaustive_cases()).items():
        for order in orders:
            script.append("DELETE FROM t;\n")
            script.append(insert_in_stored_order("t", TABLE_COLUMNS, rows, order))
            for shape in shapes:
                label = f"{table_name}|{'.'.join(map(str, order))}|{shape.name}"
                script.append(marker(label) + shape.sql + ";\n")
    output = run_labelled_script(version, "".join(script))
    result: dict[CaseKey, Output] = {}
    for label, lines in output.items():
        table_name, order_text, shape_name = label.split("|")
        result[(table_name, tuple(int(part) for part in order_text.split(".")), shape_name)] = tuple(lines)
    return result


@dataclass(frozen=True)
class AgreementSummary:
    """Item 1 result for one shape and version."""

    cases: int
    matches: int
    first_mismatch: str


def agreement(shape_name: str, evaluator: Evaluator, native: dict[CaseKey, Output],
              cases_run: Cases | None = None) -> AgreementSummary:
    """Compare native lists with `evaluator(rows in stored order)` for one shape."""
    cases = matches = 0
    first = ""
    for table_name, (rows, orders) in (cases_run or exhaustive_cases()).items():
        for order in orders:
            expected = evaluator(rows_in_order(rows, order))
            actual = native[(table_name, order, shape_name)]
            cases += 1
            if actual == expected:
                matches += 1
            elif not first:
                table_text = f"{table_name} {list(rows)}" if table_name.startswith("R") else table_name
                first = f"{table_text} stored {order}: native {list(actual)}, evaluator {list(expected)}"
    return AgreementSummary(cases, matches, first)


@dataclass(frozen=True)
class RealizabilitySummary:
    """Item 2 result for one shape, one table and one version."""

    permitted: int
    evaluator_set: int
    realized: int
    permitted_equals_evaluator_set: bool
    realized_equals_permitted: bool
    unrealized_example: str
    outside_permitted_example: str


def realizability(shape: Shape, table_name: str, native: dict[CaseKey, Output],
                  permitted_override: PermittedSet | None = None) -> RealizabilitySummary:
    """Compare the native set over all stored orders with the bag meaning."""
    rows = TABLES[table_name]
    orders = stored_orders(len(rows))
    permitted_fn = permitted_override if permitted_override is not None else shape.permitted
    permitted: set[Output] = permitted_fn(rows)
    evaluator_set = {shape.reference(rows_in_order(rows, order)) for order in orders}
    realized = {native[(table_name, order, shape.name)] for order in orders}
    missing = sorted(permitted - realized)
    outside = sorted(realized - permitted)
    return RealizabilitySummary(len(permitted), len(evaluator_set), len(realized),
                                permitted == evaluator_set, realized == permitted,
                                str(list(missing[0])) if missing else "",
                                str(list(outside[0])) if outside else "")
