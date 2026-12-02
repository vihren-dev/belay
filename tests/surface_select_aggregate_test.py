"""Acceptance cases of the aggregate SELECT queries of ADR 0027 (A07, A08, A09 and A10): groups,
`count`, `sum`, `min`, `group_concat` and the NULL and empty inputs, over the meaning of a query."""

from pathlib import Path

import pytest

from tests.surface_assertion_examples_test import check_module_chain

pytestmark = [pytest.mark.integration, pytest.mark.parser, pytest.mark.requires_lean("compiler"),
              pytest.mark.timeout(180)]

GROUP_CHAIN: tuple[tuple[str, int], ...] = (
    ("SelectGroupSupport", 0), ("SelectGroupChoices", 0), ("SelectGroupMeaning", 0),
    ("SelectGroupCases", 6))
"""The fixture modules of the grouped cases over the meaning of a query, with their axiom lines."""

COUNT_CHAIN: tuple[tuple[str, int], ...] = GROUP_CHAIN + (("SelectCallChoices", 3),
                                                          ("SelectCountCases", 5))
"""The grouped modules followed by the call choices and the `count` cases."""


def test_group_cases(runtime_root: Path, tmp_path: Path) -> None:
    """Acceptance cases A07 and A10 through the group, aggregate and order rules (`groups_partition`,
    `records_aggregate`, `Query.groupRow_mem`, `Query.exists_sorted_perm_of_mem_possibleResults`): `GROUP BY`
    with a column and with an expression term gives a partition by the key with the count of each group,
    sorted by an output column, and `HAVING count(*) > 1` keeps exactly the groups of more than one row, over
    every database with the catalog of `orders`; collated key equality is not value equality, a grouping key
    that can fail blocks the claim, a NULL condition keeps no group, and a condition on the row of a group is
    a model claim. Every proof has only logical axioms."""
    check_module_chain(runtime_root, tmp_path, GROUP_CHAIN + (("SelectHavingCases", 4),
                       ("SelectHavingWitness", 3)), timeout=90)


def test_count_cases(runtime_root: Path, tmp_path: Path) -> None:
    """Acceptance case A08 and the count rule of A09 through the ungrouped rule
    (`records_ungrouped`) and the count evaluation (`Resolved.countRows_eval`,
    `Aggregate.eval_count_of_notNull`): over every database with the catalog of `orders`, `count(*)` without
    `GROUP BY` returns one row with the number of stored rows, also 0 for no row, a grouped query over no row
    returns no row, and `count(customer)` equals `count(*)` for a NOT NULL column; without NOT NULL a NULL
    customer is not counted. Every proof has only logical axioms."""
    check_module_chain(runtime_root, tmp_path, COUNT_CHAIN, timeout=90)


def test_sum_cases(runtime_root: Path, tmp_path: Path) -> None:
    """Acceptance case A09 for `sum` through the meaning rule (`Sql.check_query_ready_catalog`) and the
    overflow rule (`Run.query_overflow_calmTable`): over every database whose catalog has a table `ledger`
    with a column `cents`, `SELECT sum(cents) FROM ledger` fails with `integer overflow` when each order of
    the rows overflows (`sumOrderTest`), and ends with one row, the sum over some order of the rows, when
    no order overflows; `Fails` follows for an overflow, and the exact integer sum for integer cents.
    Kernel instances check an overflow, a fitting sum, no row, texts that `sum` reads as integers, and a
    ledger whose overflow depends on the order, for which no claim applies. Every proof has only logical
    axioms."""
    check_module_chain(runtime_root, tmp_path, (("SelectCallChoices", 3), ("SelectSumCases", 5),
                       ("SelectSumInstances", 0),
                       ("SelectSumIntegerCases", 3)), timeout=90)


def test_extremum_and_null_cases(runtime_root: Path, tmp_path: Path) -> None:
    """Acceptance case A09 for `min`, `group_concat` and the empty and NULL inputs through the aggregate
    rules (`Resolved.extremum_spec`, `Aggregate.eval_allNull`): over every database with the catalog of
    `orders`, `min(amount)` is NULL exactly for no row and else the least amount of a row, `group_concat`
    joins the customers with commas in an order of the rows that SQLite does not promise, the model lets a
    bare column next to a grouped `min` read any row of the group, and over no row or only NULL operands
    `min`, `max`, `sum`, `avg` and `group_concat` are NULL, `total` is 0.0 and `count` is 0. Every proof
    has only logical axioms."""
    check_module_chain(runtime_root, tmp_path, COUNT_CHAIN + (("SelectExtremumCases", 3),
                       ("SelectDecidingRow", 2), ("SelectNullAggregateCases", 4)), timeout=90)
