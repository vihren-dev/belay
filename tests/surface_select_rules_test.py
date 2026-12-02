"""ADR 0027 SELECT phase rules: the run observations, their bridges and the acceptance cases."""

from pathlib import Path

import pytest

from tests.surface_assertion_examples_test import check_module_chain
from tests.surface_select_aggregate_test import COUNT_CHAIN

pytestmark = [pytest.mark.integration, pytest.mark.parser, pytest.mark.requires_lean("compiler"),
              pytest.mark.timeout(180)]

CORE_CHAIN: tuple[tuple[str, int], ...] = (
    (("SelectProjectionCases", 6), ("SelectFilterCases", 3), ("SelectComparisonCases", 5),
     ("SelectCardinalityCases", 5)) + COUNT_CHAIN
    + (("SelectHavingCases", 4), ("SelectOrderCases", 4), ("SelectProcedureCases", 9)))
"""The fixture modules of the core set A01, A02, A03, A04, A08, A10, A13 and A14, which the
procedure module proves, in import order."""


def test_run_observations(runtime_root: Path, tmp_path: Path) -> None:
    """`Run.returnsResult`, `Run.returnsRows` and `Run.returnsError` read rows, a nonempty choice and
    errors, and refuse unmodeled stops, empty choices and several outputs, also through `Holds`, `Empty`
    and `Fails`; `decide` checks `Run.returnsLists` with and without `ORDER BY`; the successful-result
    bridge applies to a concrete SELECT over every database with a catalog whose resolution has no
    aggregate and no DISTINCT, so that the output lists the results. Every proof has only logical
    axioms."""
    check_module_chain(runtime_root, tmp_path, (("SelectRunObservations", 8),), timeout=60)


def test_execution_rule(runtime_root: Path, tmp_path: Path) -> None:
    """The execution rule (`Run.send_returnsResult_select`) and its readiness premises
    (`Connection.SelectReady.of_calm`) prove a universal theorem over every database and environment;
    a possible fault blocks success and error claims (`Run.send_unready`, case B05), also where the
    query output alone has an empty result. Every proof has only logical axioms."""
    check_module_chain(runtime_root, tmp_path, (("SelectExecutionRules", 3),), timeout=60)


def test_projection_cases(runtime_root: Path, tmp_path: Path) -> None:
    """Acceptance case A01 through the result, filter and projection rules
    (`Query.mem_possibleResults_plain`, `Run.query_returnsResult_calmTable`): the motivating invoices query
    over every database, with generic table and column premises and with `db.HasCatalog invoices`, as a
    `Sql.check` claim, with an empty and a populated witness and the nullable contrast. Every proof has
    only logical axioms."""
    check_module_chain(runtime_root, tmp_path, (("SelectProjectionCases", 6),), timeout=60)


def test_filter_cases(runtime_root: Path, tmp_path: Path) -> None:
    """Acceptance cases A02 and A03 through the filter and comparison rules (`Resolved.truthy_isNot_null`,
    `Resolved.ordinary_of_truthy`): `IS NOT NULL` gives non-NULL cells with no schema constraint, and
    `amount > :minimum` gives the modeled comparison for every parameter value, over every database with
    generic premises; a CHECK that accepts NULL, a NULL or NaN parameter, the affinity of the column and
    the type of the parameter are the contrasts. Every proof has only logical axioms."""
    check_module_chain(runtime_root, tmp_path, (("SelectProjectionCases", 6), ("SelectFilterCases", 3),
                       ("SelectComparisonCases", 5)), timeout=60)


def test_cardinality_cases(runtime_root: Path, tmp_path: Path) -> None:
    """Acceptance case A04 through the result and projection rules (`Query.perm_of_mem_possibleResults_plain`,
    `Run.returnsResult.mono`): a plain projection is a permutation of the stored rows' cells, so it keeps
    their number and duplicates, and a filter bounds the number of rows; a property of each row gives no
    number of rows and no distinct rows. Existence and emptiness (`Query.forall_possibleResults_ne_nil_plain`,
    `Query.forall_possibleResults_eq_nil_plain`): `Holds` and `Empty` of a filter over every database are a
    kept row and no kept row, with an instance of each side. Every proof has only logical axioms."""
    check_module_chain(runtime_root, tmp_path, (("SelectProjectionCases", 6), ("SelectCardinalityCases", 5)),
                       timeout=60)
    check_module_chain(runtime_root, tmp_path, (("SelectExistenceCases", 3),), timeout=60)


def test_expression_cases(runtime_root: Path, tmp_path: Path) -> None:
    """Acceptance case A11 through the expression rules (`resolveStatement_select_table`, the value rules of
    `Model/{Queries/Evaluation,Programs/Clock}/ExprValueRules.lean`): a projection of a column, a parameter, an arithmetic and a CASE expression
    over every database with generic premises, with a witness; an `abs` call that can fail is not calm, has a
    fault, and its query returns neither a result nor an error, although its value rule gives a value.
    Every proof has only logical axioms."""
    check_module_chain(runtime_root, tmp_path, (("SelectProjectionCases", 6), ("SelectExpressionCases", 4)),
                       timeout=60)


def test_outcome_cases(runtime_root: Path, tmp_path: Path) -> None:
    """Acceptance cases B01, B02 and B11 through the prepare-error rule (`Run.query_prepareError`), the
    bridges of `Sql.check` and `Sql.check_stopped`: a query of a missing table returns error code 1 and no
    result for every database without that table, satisfies the matching error post and no other post; a
    read of the clock without a clock satisfies no post; a choice of results satisfies a post only when each
    alternative does, and the raw choice and each alternative keep their own traces. Every proof has only
    logical axioms."""
    check_module_chain(runtime_root, tmp_path, (("SelectOutcomeCases", 6),), timeout=60)


def test_prepare_error_cases(runtime_root: Path, tmp_path: Path) -> None:
    """Contrasts of acceptance case B11 through the body resolution law
    (`resolveStatement_select_body_prepareError`) and the prepare-error rule (`Run.query_prepareError`):
    `SELECT missing` returns error code 1 and no result for every database and environment, and a missing
    table or column in a filter, in `EXISTS`, `NOT EXISTS`, `IN`, `count(*)`, `GROUP BY`, `sum` and a pragma
    source gives error code 1, while a known column gives no error. Every proof has only logical axioms."""
    check_module_chain(runtime_root, tmp_path, (("SelectPrepareErrorCases", 1),), timeout=60)


def test_distinct_order_and_window_cases(runtime_root: Path, tmp_path: Path) -> None:
    """Acceptance cases A12, A13 and A14 through the distinct, order and window rules
    (`distinctRecords_rules`, `Query.exists_sorted_of_mem_possibleResults`,
    `Query.length_of_mem_possibleResults`): over every database with the catalog of `orders`,
    `SELECT DISTINCT customer` gives each customer once when NOCASE-equal customers are the same values,
    and no described result for `'acme'` and `'ACME'`; a sort by `amount`, no result column, gives the ids
    of all the rows in order; `LIMIT 2 OFFSET 1` gives as many rows as the window takes, with zero, one,
    many and past-end instances, and both tied winners of `LIMIT 1`. Every proof has only logical
    axioms."""
    check_module_chain(runtime_root, tmp_path, (("SelectGroupSupport", 0), ("SelectDistinctCases", 3),
                       ("SelectOrderCases", 4)), timeout=90)


def test_procedure_core_set(runtime_root: Path, tmp_path: Path) -> None:
    """The procedure `sql_select` (`Belay/Sqlite/{Queries/Automation,Schema/Dispatch,Programs/Automation}/SqlSelect.lean`) with its built-in rules and evaluation laws
    (`SqlSelectRules.lean`) proves the core set A01, A02, A03, A04, A08, A10, A13 and A14 over every database
    with the catalog of the case, with the catalog fact as its only hint, at the default heartbeat limit,
    and a phase claim that has no run and no membership hypothesis; A10 has the meaning rule of its
    groups (`keptCounts_of_meaning`) as a second hint. `sql_auto`
    (`Belay/Sqlite/{Programs/Automation,Tooling/Tests}/AutoSearch.lean`) proves the same claims and
    offers `sql_select [schema]` as the replacement, except for A10, for which it offers `sql_run` with
    both hints; an example proves A10 with that call. Every proof has only logical axioms."""
    check_module_chain(runtime_root, tmp_path, CORE_CHAIN + (("SelectAutoCases", 8),), timeout=90)


def test_run_delegation(runtime_root: Path, tmp_path: Path) -> None:
    """`sql_run` (`Belay/Sqlite/Programs/Automation/SqlRun.lean`) gives the check of one query to `sql_select`, whose
    execution rule `Sql.check_query_catalog_rows` (`Belay/Sqlite/Tooling/Counterexamples/SelectCatalogCheck.lean`) proves the check at
    a context with the connection of the database. Both tactics prove A04 and A08 as a check at the initial
    context, and `sql_run` also as a Hoare triple, over every database with the catalog of the case. Every
    proof has only logical axioms."""
    check_module_chain(runtime_root, tmp_path, CORE_CHAIN + (("SelectRunCases", 4),), timeout=90)


def test_rule_registry(runtime_root: Path, tmp_path: Path) -> None:
    """The registry of the attribute `sql_select_rule` (`Belay/Sqlite/Queries/Automation/SqlSelectRule.lean`) refuses a
    declaration that is no theorem, an unknown phase and a scoped registration, each with its message. A
    local registration of a user rule closes a goal that the built-in rules do not close, and ends with
    its section; the same claim then needs the rule applied by hand. The procedure tries the rules of a
    phase in qualified declaration-name order, not in registration order: its explanation names the first
    rule that matches. Every proof has only logical axioms."""
    check_module_chain(runtime_root, tmp_path, (("SelectGroupSupport", 0), ("SelectOrderCases", 4),
                       ("SelectRuleRegistry", 3)), timeout=90)


def test_query_checks_cover_scan_outputs_and_choices(runtime_root: Path, tmp_path: Path) -> None:
    """CatalogOutputCases tests catalog checks on a scan and a write with RETURNING. QuerySendClaims checks every selected output."""
    check_module_chain(runtime_root, tmp_path, (("CatalogOutputCases", 3), ("QuerySendClaims", 1)), timeout=60)


def test_meaning_rules(runtime_root: Path, tmp_path: Path) -> None:
    """`sql_select` without hints applies the rules over the meaning of a query block
    (`Query.meaningOn`, routed by `phasesOfFact` in `Belay/Sqlite/Schema/Dispatch/SqlSelect.lean`):
    one goal for each of the aggregate, project, order and window phases, over every source rows,
    with an aggregate block that is not listable, and two goals that need the rules for two
    permitted results of one block, once with shadowed names. A goal about the result with no list
    stays open without a hint and closes with the law `Query.mem_meaningOn_ungrouped` as a hint,
    because that law is not a registered rule. Every proof has only logical axioms."""
    check_module_chain(runtime_root, tmp_path, (("SelectMeaningCases", 8),), timeout=60)
