"""Test tables and query shapes of the scan-order fragment (items 1, 2 and 5).

Each shape carries its SQL text, the simple list evaluator (`reference`) and
the bag meaning from its definition (`permitted`). Some shapes carry named
variant evaluators that describe other candidate behaviours; they never
replace `reference`.
"""
from __future__ import annotations

import itertools
from collections.abc import Callable, Sequence
from dataclasses import dataclass, field

from reference import Block, OrderTerm, Row, bag_permitted, list_eval, nested_bag_permitted, sqlite_sort_key
from sqlite_cli import quote, quote_row

Output = tuple[str, ...]
Evaluator = Callable[[Sequence[Row]], Output]
PermittedSet = Callable[[Sequence[Row]], set[Output]]

TABLE_COLUMNS: tuple[str, ...] = ("x", "k", "g", "c")
TABLE_DDL = "CREATE TABLE t(x INTEGER, k INTEGER, g INTEGER, c TEXT COLLATE NOCASE);\n"

# Values: INTEGER and NULL in x, k, g; TEXT and NULL in c (one type per column).
# D6 has `ä` and `Ä` in c: NOCASE folds only ASCII, so DISTINCT keeps both.
TABLES: dict[str, list[Row]] = {
    "A3": [Row(5, 0, 1, "x"), Row(6, 0, 1, "X"), Row(7, 1, 2, "y")],
    "B4": [Row(1, 1, 1, "a"), Row(2, 1, 1, "A"), Row(3, None, 2, "b"), Row(None, 1, 2, "a")],
    "C5": [Row(1, 2, 1, "a"), Row(2, 1, 2, "A"), Row(2, 2, 1, "b"), Row(3, 1, 2, "B"), Row(None, None, 1, None)],
    "D6": [Row(1, 1, 1, "a"), Row(2, 2, 2, "ä"), Row(3, 1, 1, "A"), Row(4, 2, 2, "B"), Row(5, None, 1, "a"),
           Row(6, None, 2, "Ä")],
}


@dataclass(frozen=True)
class Shape:
    """One query shape with its reference evaluator and bag meaning."""

    name: str
    sql: str
    reference: Evaluator
    permitted: PermittedSet
    variants: dict[str, Evaluator] = field(default_factory=dict)
    other_permitted: dict[str, PermittedSet] = field(default_factory=dict)


def x_column(rows: Sequence[Row]) -> Output:
    """Project a list of rows to the printed `x` column."""
    return tuple(quote(row.x) for row in rows)


def x_above_one(row: Row) -> bool:
    """The predicate `x > 1` (NULL fails)."""
    return isinstance(row.x, int) and row.x > 1


def x_above_zero(row: Row) -> bool:
    """The predicate `x > 0` (NULL fails)."""
    return isinstance(row.x, int) and row.x > 0


BY_K = OrderTerm(lambda row: row.k)
BY_K_DESC = OrderTerm(lambda row: row.k, descending=True)


def block_shape(name: str, sql: str, block: Block) -> Shape:
    """A single-block shape `SELECT x FROM t ...`."""
    return Shape(name, sql, lambda rows: x_column(list_eval(rows, block)),
                 lambda bag: {x_column(rows) for rows in bag_permitted(bag, block)})


def nested_shape(name: str, sql: str, inner: Block, outer: Block) -> Shape:
    """A shape `SELECT x FROM (inner) outer`; the list evaluator feeds the inner list on."""
    return Shape(name, sql, lambda rows: x_column(list_eval(list_eval(rows, inner), outer)),
                 lambda bag: {x_column(rows) for rows in nested_bag_permitted(bag, inner, outer)})


def concat_x(rows: Sequence[Row]) -> Output:
    """group_concat(x) over a list: NULLs skipped, NULL for no values."""
    values = [str(row.x) for row in rows if row.x is not None]
    return (quote(",".join(values)) if values else "NULL",)


def concat_permitted(bag: Sequence[Row], order: Sequence[OrderTerm]) -> set[Output]:
    """group_concat over a ranked input: any arrangement inside each tie group."""
    return {concat_x(rows) for rows in bag_permitted(bag, Block(order=order))}


def nocase_class(row: Row) -> tuple[int, int | str]:
    """The NOCASE equivalence class of column c."""
    return sqlite_sort_key(row.c, nocase=True)


def distinct_first(rows: Sequence[Row]) -> Output:
    """DISTINCT c: first occurrence kept, in first-occurrence order."""
    seen: dict[tuple[int, int | str], Row] = {}
    for row in rows:
        seen.setdefault(nocase_class(row), row)
    return tuple(quote(row.c) for row in seen.values())


def distinct_permitted(bag: Sequence[Row]) -> set[Output]:
    """DISTINCT c by definition: any member of each class, classes in any arrangement."""
    classes: dict[tuple[int, int | str], set[str]] = {}
    for row in bag:
        classes.setdefault(nocase_class(row), set()).add(quote(row.c))
    result: set[Output] = set()
    for arrangement in itertools.permutations(classes.values()):
        result |= set(itertools.product(*arrangement))
    return result


def group_bare(rows: Sequence[Row], take_last: bool, with_count: bool = False) -> Output:
    """SELECT g, x [, count(*)] GROUP BY g: groups in g order, x from the first or last row."""
    groups: dict[tuple[int, int | str], list[Row]] = {}
    for row in rows:
        groups.setdefault(sqlite_sort_key(row.g), []).append(row)
    return tuple(quote_row((members[0].g, members[-1 if take_last else 0].x)
                           + ((len(members),) if with_count else ()))
                 for _, members in sorted(groups.items()))


def group_bare_permitted(bag: Sequence[Row], any_group_order: bool, with_count: bool = False) -> set[Output]:
    """Bare x by definition: any member's x per group; groups in any order or in g order."""
    sizes: dict[tuple[int, int | str], int] = {}
    for row in bag:
        sizes[sqlite_sort_key(row.g)] = sizes.get(sqlite_sort_key(row.g), 0) + 1
    groups: dict[tuple[int, int | str], set[str]] = {}
    for row in bag:
        key = sqlite_sort_key(row.g)
        groups.setdefault(key, set()).add(quote_row((row.g, row.x) + ((sizes[key],) if with_count else ())))
    ordered = [members for _, members in sorted(groups.items())]
    arrangements = itertools.permutations(ordered) if any_group_order else [tuple(ordered)]
    result: set[Output] = set()
    for arrangement in arrangements:
        result |= set(itertools.product(*arrangement))
    return result


SHAPES: list[Shape] = [
    block_shape("scan", "SELECT x FROM t", Block()),
    block_shape("where", "SELECT x FROM t WHERE x > 1", Block(where=x_above_one)),
    block_shape("limit", "SELECT x FROM t LIMIT 2", Block(limit=2)),
    block_shape("limit-offset", "SELECT x FROM t LIMIT 2 OFFSET 1", Block(offset=1, limit=2)),
    block_shape("order", "SELECT x FROM t ORDER BY k", Block(order=(BY_K,))),
    block_shape("order-desc", "SELECT x FROM t ORDER BY k DESC", Block(order=(BY_K_DESC,))),
    block_shape("order-limit1", "SELECT x FROM t ORDER BY k LIMIT 1", Block(order=(BY_K,), limit=1)),
    block_shape("order-desc-limit1", "SELECT x FROM t ORDER BY k DESC LIMIT 1", Block(order=(BY_K_DESC,), limit=1)),
    block_shape("order-window", "SELECT x FROM t ORDER BY k LIMIT 2 OFFSET 1", Block(order=(BY_K,), offset=1, limit=2)),
    block_shape("where-order-limit", "SELECT x FROM t WHERE x > 1 ORDER BY k LIMIT 1",
                Block(where=x_above_one, order=(BY_K,), limit=1)),
    Shape("distinct-nocase", "SELECT DISTINCT c FROM t", distinct_first, distinct_permitted),
    Shape("group-concat", "SELECT group_concat(x) FROM t", concat_x, lambda bag: concat_permitted(bag, ())),
    Shape("group-concat-sub-order", "SELECT group_concat(x) FROM (SELECT x FROM t ORDER BY k)",
          lambda rows: concat_x(list_eval(rows, Block(order=(BY_K,)))),
          lambda bag: concat_permitted(bag, (BY_K,)),
          other_permitted={"subquery order forgotten": lambda bag: concat_permitted(bag, ())}),
    nested_shape("nested-limit-limit", "SELECT x FROM (SELECT x FROM t LIMIT 3) LIMIT 2",
                 Block(limit=3), Block(limit=2)),
    nested_shape("nested-limit-where", "SELECT x FROM (SELECT x FROM t LIMIT 3) WHERE x > 1",
                 Block(limit=3), Block(where=x_above_one)),
    nested_shape("nested-window-order",
                 "SELECT x FROM (SELECT x, k FROM t WHERE x > 0 LIMIT 2 OFFSET 1) ORDER BY k LIMIT 1",
                 Block(where=x_above_zero, offset=1, limit=2), Block(order=(BY_K,), limit=1)),
    Shape("group-bare", "SELECT g, x FROM t GROUP BY g", lambda rows: group_bare(rows, take_last=False),
          lambda bag: group_bare_permitted(bag, any_group_order=True),
          variants={"last row of group": lambda rows: group_bare(rows, take_last=True)},
          other_permitted={"groups in g order": lambda bag: group_bare_permitted(bag, any_group_order=False)}),
    Shape("group-bare-count", "SELECT g, x, count(*) FROM t GROUP BY g",
          lambda rows: group_bare(rows, take_last=False, with_count=True),
          lambda bag: group_bare_permitted(bag, any_group_order=True, with_count=True),
          variants={"last row of group": lambda rows: group_bare(rows, take_last=True, with_count=True)},
          other_permitted={"groups in g order":
                           lambda bag: group_bare_permitted(bag, any_group_order=False, with_count=True)}),
]
