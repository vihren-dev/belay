"""Reference evaluators for one query block over a table read in stored order.

Two meanings of the same block are given here, written independently:

* `list_eval` is the simple deterministic list evaluator of claim B: read the
  rows in stored order, keep the rows that pass WHERE, stable sort by the
  ORDER BY terms, then apply OFFSET and LIMIT.
* `bag_permitted` is the bag meaning taken from its definition: tie groups
  are bags, the window may cut a group and take any sub-bag of it, and the
  rows inside a group may come in any arrangement.

Values are INTEGER, TEXT or NULL and are compared in SQLite's order
(NULL < numbers < text); TEXT compares with BINARY unless `nocase` is set.
"""
from __future__ import annotations

import itertools
import string
from collections.abc import Callable, Sequence
from dataclasses import dataclass, field
from typing import NamedTuple

Value = int | str | None


class Row(NamedTuple):
    """One row of the test table t(x, k, g, c)."""

    x: Value
    k: Value
    g: Value
    c: Value


Predicate = Callable[[Row], bool]


# SQLite's NOCASE folds only the ASCII letters A-Z; `Ä` and `ä` stay different.
ASCII_TO_LOWER = str.maketrans(string.ascii_uppercase, string.ascii_lowercase)


def sqlite_sort_key(value: Value, nocase: bool = False) -> tuple[int, int | str]:
    """Key that orders values like SQLite: NULL first, then numbers, then text.

    With `nocase`, text compares as NOCASE does: ASCII A-Z folded to a-z, every
    other character (also non-ASCII letters) compared by its code point. This holds
    for the text values of the experiment, which have no NUL character.
    """
    if value is None:
        return (0, 0)
    if isinstance(value, int):
        return (1, value)
    return (2, value.translate(ASCII_TO_LOWER) if nocase else value)


@dataclass(frozen=True)
class OrderTerm:
    """One ORDER BY term: a column getter and its direction."""

    column: Callable[[Row], Value]
    descending: bool = False


@dataclass(frozen=True)
class Block:
    """One query block of the fragment: WHERE, ORDER BY, OFFSET, LIMIT."""

    where: Predicate | None = None
    order: Sequence[OrderTerm] = field(default_factory=tuple)
    offset: int = 0
    limit: int | None = None


def stable_sort(rows: Sequence[Row], order: Sequence[OrderTerm]) -> list[Row]:
    """Stable sort by several terms: sort by the last term first."""
    result = list(rows)
    for term in reversed(order):
        result.sort(key=lambda row: sqlite_sort_key(term.column(row)), reverse=term.descending)
    return result


def window(rows: Sequence[Row], offset: int, limit: int | None) -> list[Row]:
    """Apply OFFSET and LIMIT to a list."""
    end = None if limit is None else offset + limit
    return list(rows[offset:end])


def list_eval(rows_in_stored_order: Sequence[Row], block: Block) -> list[Row]:
    """The deterministic list evaluator of claim B."""
    kept = [row for row in rows_in_stored_order if block.where is None or block.where(row)]
    return window(stable_sort(kept, block.order), block.offset, block.limit)


def tie_groups(rows: Sequence[Row], order: Sequence[OrderTerm]) -> list[list[Row]]:
    """Split a bag into tie groups, ordered by the ORDER BY terms.

    The groups are formed by equal key tuples; the group order is found by
    sorting one representative per group, so no tie order is involved.
    """
    if not order:
        return [list(rows)]
    def key_of(row: Row) -> tuple[tuple[int, int | str], ...]:
        """The tuple of sort keys of `row` under all ORDER BY terms."""
        return tuple(sqlite_sort_key(term.column(row)) for term in order)
    groups: dict[tuple[tuple[int, int | str], ...], list[Row]] = {}
    for row in rows:
        groups.setdefault(key_of(row), []).append(row)
    representatives = stable_sort([members[0] for members in groups.values()], order)
    return [groups[key_of(representative)] for representative in representatives]


def bag_permitted(bag: Sequence[Row], block: Block) -> set[tuple[Row, ...]]:
    """All lists the bag meaning permits for `block` over the bag `bag`."""
    kept = [row for row in bag if block.where is None or block.where(row)]
    start = block.offset
    end = len(kept) if block.limit is None else min(len(kept), block.offset + block.limit)
    choices: list[set[tuple[Row, ...]]] = []
    position = 0
    for group in tie_groups(kept, block.order):
        take = max(0, min(position + len(group), end) - max(position, start))
        choices.append(set(itertools.permutations(group, take)))
        position += len(group)
    return {sum(parts, ()) for parts in itertools.product(*choices)}


def as_bag(rows: Sequence[Row]) -> tuple[Row, ...]:
    """Canonical form of a bag of rows, for deduplication."""
    return tuple(sorted(rows, key=repr))


def nested_bag_permitted(bag: Sequence[Row], inner: Block, outer: Block) -> set[tuple[Row, ...]]:
    """Bag meaning of `outer` over a FROM subquery `inner`: the inner order is forgotten."""
    inner_bags = {as_bag(rows) for rows in bag_permitted(bag, inner)}
    result: set[tuple[Row, ...]] = set()
    for inner_bag in inner_bags:
        result |= bag_permitted(inner_bag, outer)
    return result
