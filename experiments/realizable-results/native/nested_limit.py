"""Item 6: a FROM subquery with LIMIT under an outer ORDER BY.

Item 1's nested shapes each had an outer LIMIT or an outer WHERE. Without them, SQLite can
flatten `SELECT x FROM (SELECT x FROM t LIMIT n) ORDER BY x` into one block
that sorts first and applies the inner LIMIT after the sort. Two evaluators
describe the shapes here:

* `composed`: the list evaluator of claim B, block by block: the inner block
  on the stored order, its list fed to the outer block.
* `limit after the outer sort`: the flattened form: apply both WHERE
  clauses, stable sort by the outer ORDER BY, apply DISTINCT, then the inner
  window, then the outer window.

The bag meaning lets the inner block take any window of any arrangement of
its input; the outer block then filters and sorts that bag.
"""
from __future__ import annotations

from collections.abc import Callable, Sequence
from dataclasses import dataclass, field

from fragment import Output, Shape, concat_x, x_column
from reference import Block, OrderTerm, Predicate, Row, list_eval, nested_bag_permitted, stable_sort, window
from sqlite_cli import quote_row

FLATTENED = "limit after the outer sort"
Projection = Callable[[Sequence[Row]], Output]

BY_X = (OrderTerm(lambda row: row.x),)
BY_X_DESC = (OrderTerm(lambda row: row.x, descending=True),)


def x_above_one(row: Row) -> bool:
    """The predicate `x > 1` (NULL fails)."""
    return isinstance(row.x, int) and row.x > 1


def count_min(rows: Sequence[Row]) -> Output:
    """`count(*), min(x)` over a list: min skips NULL and is NULL for no values."""
    values = [row.x for row in rows if isinstance(row.x, int)]
    return (quote_row((len(rows), min(values) if values else None)),)


def distinct_rows(rows: Sequence[Row]) -> list[Row]:
    """DISTINCT x over a list: keep the first row of each x value."""
    seen: dict[object, Row] = {}
    for row in rows:
        seen.setdefault(row.x, row)
    return list(seen.values())


@dataclass(frozen=True)
class NestedSpec:
    """`SELECT [DISTINCT] proj FROM (inner) [WHERE] [ORDER BY] [LIMIT]`, as data."""

    inner: Block
    outer_where: Predicate | None = None
    outer_order: tuple[OrderTerm, ...] = ()
    outer_limit: int | None = None
    distinct: bool = False
    project: Projection = field(default=x_column)

    def outer_tail(self, rows: Sequence[Row]) -> Output:
        """DISTINCT, the outer LIMIT and the projection, after the outer sort."""
        kept = distinct_rows(rows) if self.distinct else list(rows)
        return self.project(window(kept, 0, self.outer_limit))

    def composed(self, rows_in_stored_order: Sequence[Row]) -> Output:
        """The list evaluator of claim B, block by block."""
        inner = list_eval(rows_in_stored_order, self.inner)
        return self.outer_tail(list_eval(inner, Block(where=self.outer_where, order=self.outer_order)))

    def flattened(self, rows_in_stored_order: Sequence[Row]) -> Output:
        """Filter by both WHERE clauses, sort, DISTINCT, then the inner window, then the outer tail."""
        kept = [row for row in rows_in_stored_order
                if all(where is None or where(row) for where in (self.inner.where, self.outer_where))]
        ordered = stable_sort(kept, self.outer_order)
        ordered = distinct_rows(ordered) if self.distinct else ordered
        return self.outer_tail(window(ordered, self.inner.offset, self.inner.limit))

    def permitted(self, bag: Sequence[Row]) -> set[Output]:
        """Bag meaning: any inner window of any arrangement, then the outer block on that bag."""
        outer = Block(where=self.outer_where, order=self.outer_order)
        return {self.outer_tail(rows) for rows in nested_bag_permitted(bag, self.inner, outer)}

    def shape(self, name: str, sql: str) -> Shape:
        """The shape with `composed` as reference and the flattened form as a named variant."""
        return Shape(name, sql, self.composed, self.permitted, variants={FLATTENED: self.flattened})


SUB_LIMIT_2 = NestedSpec(Block(limit=2), outer_order=BY_X)
INNER = "(SELECT x FROM t LIMIT 2)"

SHAPES: list[Shape] = [
    SUB_LIMIT_2.shape("limit2-order", f"SELECT x FROM {INNER} ORDER BY x"),
    NestedSpec(Block(limit=3), outer_order=BY_X).shape(
        "limit3-order", "SELECT x FROM (SELECT x FROM t LIMIT 3) ORDER BY x"),
    NestedSpec(Block(limit=2), outer_order=BY_X_DESC).shape(
        "limit2-order-desc", f"SELECT x FROM {INNER} ORDER BY x DESC"),
    NestedSpec(Block(offset=1, limit=2), outer_order=BY_X).shape(
        "window-order", "SELECT x FROM (SELECT x FROM t LIMIT 2 OFFSET 1) ORDER BY x"),
    NestedSpec(Block(where=x_above_one, limit=2), outer_order=BY_X).shape(
        "inner-where-order", "SELECT x FROM (SELECT x FROM t WHERE x > 1 LIMIT 2) ORDER BY x"),
    NestedSpec(Block(limit=3), outer_where=x_above_one, outer_order=BY_X).shape(
        "outer-where-order", "SELECT x FROM (SELECT x FROM t LIMIT 3) WHERE x > 1 ORDER BY x"),
    NestedSpec(Block(limit=2), project=concat_x).shape("concat", f"SELECT group_concat(x) FROM {INNER}"),
    NestedSpec(Block(limit=2), project=count_min).shape("count-min", f"SELECT count(*), min(x) FROM {INNER}"),
]

# Variations of `limit2-order`: the same inner block, a changed outer query.
VARIATIONS: list[Shape] = [
    NestedSpec(Block(limit=2), outer_order=BY_X, outer_limit=5).shape(
        "outer LIMIT 5", f"SELECT x FROM {INNER} ORDER BY x LIMIT 5"),
    SUB_LIMIT_2.shape("outer LIMIT -1", f"SELECT x FROM {INNER} ORDER BY x LIMIT -1"),
    SUB_LIMIT_2.shape("outer WHERE 1", f"SELECT x FROM {INNER} WHERE 1 ORDER BY x"),
    SUB_LIMIT_2.shape("outer WHERE x = x OR x IS NULL", f"SELECT x FROM {INNER} WHERE x = x OR x IS NULL ORDER BY x"),
    NestedSpec(Block(limit=2), outer_order=BY_X, distinct=True).shape(
        "outer DISTINCT", f"SELECT DISTINCT x FROM {INNER} ORDER BY x"),
    SUB_LIMIT_2.shape("outer ORDER BY x + 0", f"SELECT x FROM {INNER} ORDER BY x + 0"),
    SUB_LIMIT_2.shape("join with a one-row subquery",
                      f"SELECT s.x FROM {INNER} AS s, (SELECT 1 AS one) ORDER BY s.x"),
    SUB_LIMIT_2.shape("plain CTE", "WITH s AS (SELECT x FROM t LIMIT 2) SELECT x FROM s ORDER BY x"),
    SUB_LIMIT_2.shape("CTE AS MATERIALIZED",
                      "WITH s AS MATERIALIZED (SELECT x FROM t LIMIT 2) SELECT x FROM s ORDER BY x"),
    SUB_LIMIT_2.shape("CTE AS NOT MATERIALIZED",
                      "WITH s AS NOT MATERIALIZED (SELECT x FROM t LIMIT 2) SELECT x FROM s ORDER BY x"),
    SUB_LIMIT_2.shape("inner ORDER BY rowid",
                      "SELECT x FROM (SELECT x FROM t ORDER BY rowid LIMIT 2) ORDER BY x"),
]
