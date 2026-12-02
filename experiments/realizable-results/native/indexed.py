"""Item 5: ORDER BY tie shapes on a plain rowid table that has an index.

The table is stored in every order, as in item 1, but an index exists on the
ORDER BY column `k`, on `(k, x)` or on `(k, x DESC)`. If SQLite reads the
index to satisfy ORDER BY, ties come out in index order, not stored order.
The variant evaluator `index order` describes that: sort the stored rows by
the index columns (ties by rowid), reverse the whole list for ORDER BY DESC,
then apply WHERE and the window.
"""
from __future__ import annotations

from collections.abc import Sequence
from dataclasses import dataclass

from fragment import BY_K, SHAPES, TABLES, Evaluator, Shape, x_column
from fragment_run import AgreementSummary, agreement, realizability, run_fragment
from reference import Block, OrderTerm, Row, stable_sort, window
from sqlite_cli import run_labelled_script, marker

BY_X = OrderTerm(lambda row: row.x)
BY_X_DESC = OrderTerm(lambda row: row.x, descending=True)

INDEXES: dict[str, tuple[str, tuple[OrderTerm, ...]]] = {
    "index on (k)": ("CREATE INDEX t_k ON t(k);\n", (BY_K,)),
    "index on (k, x)": ("CREATE INDEX t_k_x ON t(k, x);\n", (BY_K, BY_X)),
    "index on (k, x DESC)": ("CREATE INDEX t_k_xd ON t(k, x DESC);\n", (BY_K, BY_X_DESC)),
}

# The shape name, its block, and whether ORDER BY is DESC.
TIE_SHAPES: dict[str, tuple[Block, bool]] = {
    "order": (Block(order=(BY_K,)), False),
    "order-desc": (Block(order=(OrderTerm(lambda row: row.k, descending=True),)), True),
    "order-limit1": (Block(order=(BY_K,), limit=1), False),
    "order-desc-limit1": (Block(order=(OrderTerm(lambda row: row.k, descending=True),), limit=1), True),
    "order-window": (Block(order=(BY_K,), offset=1, limit=2), False),
    "where-order-limit": (Block(where=lambda row: isinstance(row.x, int) and row.x > 1, order=(BY_K,), limit=1),
                          False),
}


def index_order_evaluator(index_terms: Sequence[OrderTerm], block: Block, descending: bool) -> Evaluator:
    """Variant: rows in index order (ties by rowid), reversed for DESC, then WHERE and window."""
    def evaluate(rows_in_stored_order: Sequence[Row]) -> tuple[str, ...]:
        """The printed x column of `block` with the rows read in index order."""
        ordered = stable_sort(rows_in_stored_order, index_terms)
        if descending:
            ordered.reverse()
        kept = [row for row in ordered if block.where is None or block.where(row)]
        return x_column(window(kept, block.offset, block.limit))
    return evaluate


def tie_shapes() -> list[Shape]:
    """The fragment shapes with ORDER BY ties, in item 1's definitions."""
    return [shape for shape in SHAPES if shape.name in TIE_SHAPES]


@dataclass(frozen=True)
class IndexedResult:
    """Item 5 result for one index, tie shape and version."""

    index_name: str
    shape_name: str
    with_evaluator: AgreementSummary
    with_index_order: AgreementSummary
    permitted_total: int
    realized_total: int
    tables_realizing_all: int


def run_indexed(version: str) -> list[IndexedResult]:
    """For each index and tie shape: agreement with the evaluator and with `index order`,
    and whether the native set over all stored orders still equals the bag meaning."""
    results: list[IndexedResult] = []
    for index_name, (ddl, index_terms) in INDEXES.items():
        native = run_fragment(version, tie_shapes(), extra_ddl=ddl)
        for shape in tie_shapes():
            block, descending = TIE_SHAPES[shape.name]
            sets = [realizability(shape, table_name, native) for table_name in TABLES]
            results.append(IndexedResult(
                index_name, shape.name, agreement(shape.name, shape.reference, native),
                agreement(shape.name, index_order_evaluator(index_terms, block, descending), native),
                sum(item.permitted for item in sets), sum(item.realized for item in sets),
                sum(1 for item in sets if item.realized_equals_permitted)))
    return results


def query_plans(version: str) -> dict[tuple[str, str], str]:
    """EXPLAIN QUERY PLAN of each tie shape under each index, on the C5 rows."""
    script = ["CREATE TABLE t(x INTEGER, k INTEGER, g INTEGER, c TEXT COLLATE NOCASE);\n"]
    for row in TABLES["C5"]:
        script.append(f"INSERT INTO t VALUES ({', '.join('NULL' if v is None else repr(v) for v in row)});\n")
    labels: list[tuple[str, str]] = []
    for index_name, (ddl, _) in INDEXES.items():
        script.append(ddl)
        for shape in tie_shapes():
            script.append(marker(str(len(labels))) + "EXPLAIN QUERY PLAN " + shape.sql + ";\n")
            labels.append((index_name, shape.name))
        script.append(f"DROP INDEX {ddl.split()[2]};\n")
    output = run_labelled_script(version, "".join(script))
    return {label: " / ".join(line.strip() for line in output[str(number)][1:])
            for number, label in enumerate(labels)}
