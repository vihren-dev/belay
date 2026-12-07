"""ADR 0027 SELECT phase rules of sources and contexts: joins, subqueries, compounds, derived and
table-free sources, and window parameters, through their acceptance cases."""

from pathlib import Path

import pytest

from tests.surface_assertion_examples_test import check_module_chain

pytestmark = [pytest.mark.integration, pytest.mark.parser, pytest.mark.requires_lean("compiler"),
              pytest.mark.timeout(180)]


DERIVED_SUPPORT = (
    ("SelectDerivedDemand", 0), ("SelectDerivedJoin", 0), ("SelectDerivedOverflow", 0),
    ("SelectDerivedReadiness", 0), ("SelectDerivedSupport", 3),
)
"""The linked readiness proof and the result rule for the A17 projection."""


def test_join_cases(runtime_root: Path, tmp_path: Path) -> None:
    """Acceptance cases A05 and A06 through the join rules (`joinRows_inner`, `joinRows_left`,
    `joinRows_right`, `joinRows_full`, `joinRows_inner_length_of_unique`), the two-table source rule and
    the calm execution rule: over every database with the catalog of `shop`, an inner join gives each order
    with each matching customer, and as many rows as orders when each order has one match; a left join
    keeps each order, a right join each customer, a full join both, with NULL cells for the missing side.
    The instances show a removed and a multiplied order and a NULL name of a NOT NULL column. Every proof
    has only logical axioms."""
    check_module_chain(runtime_root, tmp_path, (("SelectGroupSupport", 0), ("SelectJoinSupport", 0),
                       ("SelectJoinCases", 3), ("SelectOuterJoinCases", 5)), timeout=90)


def test_subquery_cases(runtime_root: Path, tmp_path: Path) -> None:
    """Acceptance cases A18 and A19 through the subquery rules (`statement_one`, `subqueryRun_of_faultless`,
    `results_eq_nil_iff_plain`, `results_plain_unordered`, `windowCertain_of_short`) and the faultless
    execution rule: over every database with the catalog of `shop`, a correlated EXISTS keeps exactly the
    customers with a witness order and NOT EXISTS the others; IN and NOT IN read the first column of every
    order; a scalar subquery gives the amount of the one witness, or NULL. The instances show two outer rows
    with different subquery runs, NOT IN over a NULL, and an empty scalar subquery. Every proof has only
    logical axioms."""
    check_module_chain(runtime_root, tmp_path, (("SelectGroupSupport", 0), ("SelectJoinSupport", 0),
                       ("SelectJoinCases", 3), ("SelectSubquerySupport", 0), ("SelectExistsCases", 5),
                       ("SelectInCases", 4), ("SelectScalarCases", 2)), timeout=120)


def test_expression_subquery_link(runtime_root: Path, tmp_path: Path) -> None:
    """Check Query.linkReaders?, Query.expandReaders? and ExpressionBody.cells on shared reads,
    correlated keys and the resolution boundaries that protect the evaluator."""
    check_module_chain(runtime_root, tmp_path, (("ExpressionLinkCases", 0),))


def test_expression_subquery_table(runtime_root: Path, tmp_path: Path) -> None:
    """Check ExpressionRoot.run, ExpressionRoot.Valid and ExpressionRoot.withTable on shared choices,
    depth boundaries and softened faults. Check scalarPickValid and selectFirst on ties.
    Check ExpressionRoot.sound and check_sound on scalar, membership and existence readers.
    Check Query.linkReaders? and ExpressionRoot.meaning when a deciding scalar cannot bind LIMIT."""
    check_module_chain(runtime_root, tmp_path, (("ExpressionTableCases", 0), ("ExpressionRankingCases", 0),
                      ("ExpressionMeaningCases", 1)))


def test_expression_completeness(runtime_root: Path, tmp_path: Path) -> None:
    """Check completeness on concatenation orders, tied scalar cells and shared expression reads."""
    check_module_chain(runtime_root, tmp_path, (("ExpressionCompleteCases", 0),
                       ("ExpressionSharedCompleteCases", 0)), timeout=120)


def test_expression_finder(runtime_root: Path, tmp_path: Path) -> None:
    """Check ExpressionRoot.findCertificate on scalar ties, cut membership and shared keys."""
    check_module_chain(runtime_root, tmp_path, (("ExpressionFinderCases", 0),))


def test_expression_dispatch(runtime_root: Path, tmp_path: Path) -> None:
    """Check public SELECT outputs and initial-table agreement for expression reads.
    Check alternate scalar and membership certificates for sorted literal UNION ALL terms."""
    check_module_chain(runtime_root, tmp_path, (("ExpressionDispatchCases", 0),))


def test_expression_writes(runtime_root: Path, tmp_path: Path) -> None:
    """Check Database.run on INSERT, UPDATE and DELETE with fixed and varying subqueries.
    Check the returned Output and the target rows on the resulting connection."""
    check_module_chain(runtime_root, tmp_path, (("ExpressionWriteCases", 0),))


def test_expression_readiness(runtime_root: Path, tmp_path: Path) -> None:
    """Check all-row expression readiness on correlated leaves, fixed cells and skipped failures.
    Check that a successful sample over a mixed sum cannot establish a definite ending."""
    check_module_chain(runtime_root, tmp_path, (("ExpressionReadinessCases", 0),))


def test_compound_cases(runtime_root: Path, tmp_path: Path) -> None:
    """Acceptance case A16 through the compound rules (`Compound.ending_done`, `SelectReady.of_compound`,
    `perm_of_mem_possibleResults_compound`, the membership rules of UNION, INTERSECT and EXCEPT) and the
    compound execution rule: over every database with the catalog of `shop`, UNION ALL of the customer ids
    and the order customer ids keeps the count of each row, and UNION, INTERSECT and EXCEPT give each row
    once with the members of their rules. The instances show a row that UNION ALL keeps twice and UNION
    once. The partition_reads_agree proof uses Output.bag_eq_iff_perm to compare a split on
    NULL with a single read. Other checks cover representation ties, signed zero, NaNs and
    byte prefixes. Every proof has only logical axioms."""
    check_module_chain(runtime_root, tmp_path, (("SelectGroupSupport", 0), ("SelectJoinSupport", 0),
                       ("SelectJoinCases", 3), ("SelectCompoundInputs", 2),
                       ("SelectCompoundSupport", 2), ("SelectCompoundCases", 5)),
                       timeout=120)


def test_derived_cases(runtime_root: Path, tmp_path: Path) -> None:
    """Acceptance case A17 through the derived source rule (`Query.source_derived`,
    `Query.windowCertain_unwindowed`) and the faultless execution rule: over every database with its
    catalog, a derived table, a common table expression and a view over the big orders return the
    `customer_id` of each big order, through one rule for the inner query. The instances show a derived
    column that is NULL although its source column is NOT NULL, and a derived table with LIMIT 1 and no
    ORDER BY, whose permitted results include each stored customer ID. The linked certificate check verifies
    the LIMIT and group_concat choices against the stored scan order. The readiness examples
    check the endings when each valid order succeeds, overflows or changes operand demand."""
    check_module_chain(runtime_root, tmp_path, (("SelectGroupSupport", 0), ("SelectJoinSupport", 0),
                       ("SelectJoinCases", 3), *DERIVED_SUPPORT, ("SelectDerivedCases", 4),
                       ("NestedChoiceCases", 0), ("SelectDerivedWindow", 0), ("NestedDispatchCases", 0),
                       ("NestedSumEndings", 0), ("NestedReadinessCases", 0)),
                       timeout=120)


def test_source_cases(runtime_root: Path, tmp_path: Path) -> None:
    """Acceptance case A20 through the source rules of a query without a table (`Query.source_none`,
    `Query.source_pragma`, `Query.source_each`, `Query.source_each_fault`): over every database,
    `SELECT 1 + 2` returns the one row 3; over every database with the catalog of `shop`, a pragma source
    returns the column names, and `json_each(?)` returns the value cell of each JSON row of the bound
    value; a malformed JSON argument gives no result and no error, because its fault stays. The instances
    show `count(*)` without FROM, which counts the one row with no cells. Every proof has only logical
    axioms."""
    check_module_chain(runtime_root, tmp_path, (("SelectGroupSupport", 0), ("SelectJoinSupport", 0),
                       ("SelectJoinCases", 3), *DERIVED_SUPPORT, ("SelectSourceCases", 4)),
                       timeout=120)


def test_parameter_window_cases(runtime_root: Path, tmp_path: Path) -> None:
    """Acceptance case A15 through the faultless execution rule with a bound window and the mismatch rule
    (`resolvedStepOutput_select_mismatch`, `Run.query_mismatch`): over every database with the catalog of
    `orders`, LIMIT ? OFFSET ? with integer values gives the window of the sorted rows, and a LIMIT value
    that is no integer gives the error `datatype mismatch` and no result. The instances show text values
    that SQLite reads as integers, an OFFSET that fails after LIMIT 2, and LIMIT 0, which does not read the
    OFFSET; the contrasts show that a negative LIMIT or OFFSET has no bound, and that a negative LIMIT reads
    a NULL or missing OFFSET and fails, also with `WHERE 0`. Every proof has only logical axioms."""
    check_module_chain(runtime_root, tmp_path, (("SelectGroupSupport", 0), ("SelectOrderCases", 4),
                       ("SelectParameterWindowCases", 4)), timeout=90)


@pytest.fixture(scope="module")
def context_imports(runtime_root: Path, tmp_path_factory: pytest.TempPathFactory) -> Path:
    """Compile and audit the context modules that both the counter and DELETE cases import."""
    directory = tmp_path_factory.mktemp("select-context")
    check_module_chain(runtime_root, directory, (
        ("SelectGroupSupport", 0), ("SelectJoinSupport", 0), ("SelectJoinCases", 3),
        *DERIVED_SUPPORT, ("SelectContextCases", 4)), timeout=120)
    return directory


def test_context_cases(runtime_root: Path, tmp_path: Path, context_imports: Path) -> None:
    """Acceptance cases A21 and A22. At any context with the catalog of shop, sql_select uses
    Sql.check_query_catalog_rows_at to prove the big-orders query reads the qualifying rows.
    From a catalog hint, sql_run proves that DELETE preserves name resolution.
    A DELETE that reads changes() also requires a known counter. At every context whose
    counters know `changes()`, `SELECT changes()` returns that value and keeps the connection. The
    instances show a result from the start that does not hold after a delete, and `changes()`, which has
    no result in the default environment but the count of the delete after it."""
    check_module_chain(runtime_root, tmp_path, (("SelectCounterContextCases", 1),),
                       imports=context_imports)


def test_delete_and_function_cases(
        runtime_root: Path, tmp_path: Path, context_imports: Path) -> None:
    """Check scalarSucceeds, jsonSucceeds and extractInputs_iff for function calls.
    Check cover_delete with the scalar, JSON and inProjection rules. Check that sql_run proves
    the shop equivalence, the compiled plans agree, and an earlier SQL error differs from a
    final error. Audit the axioms of each proof."""
    check_module_chain(runtime_root, tmp_path, (
        ("FunctionCallSafetyCases", 8), ("DeleteCoverageCases", 14), ("DeleteLastOutput", 1)),
        imports=context_imports)


def test_function_fault_cases(runtime_root: Path, tmp_path: Path) -> None:
    """Check Run.send_mustFail, resolvedStepOutput_select_mustFail, SelectReady.of_phases and
    queryContext_of_quiet on ABS. Audit success on 1, overflow on the least integer and the
    empty result when WHERE 0 skips the fault, including the negative claims."""
    check_module_chain(runtime_root, tmp_path, (("SelectFunctionFaultCases", 3),), timeout=90)


def test_row_filter_algebra(runtime_root: Path, tmp_path: Path) -> None:
    """Check the four row-filter relations on empty, singleton, concatenated and duplicate
    inputs and on SQL NULL. Check IS NOT row survival and the projected bag after DELETE. Audit all proofs, including the singleton truth tables."""
    check_module_chain(runtime_root, tmp_path, (("RowFilterCases", 7),), timeout=30)


def test_compiled_select_profiles(runtime_root: Path, tmp_path: Path) -> None:
    """Check Script.compileLastOutput? on bound singleton SELECTs and unsupported SQL shapes.
    CompiledScript.Filter.expr and Filter.both normalize conjunctions and retain distinct bindings.
    sql_run reports which side is unsupported and closes identical or rejecting plans.
    Script.compileScan? normalizes empty scans. CompiledScript.same_of_eq certifies equal plans.
    Different plans leave the last-output equality for the caller.
    CompiledExpr.compile and CompiledExpr.run preserve faults and evaluate row-dependent sums."""
    check_module_chain(runtime_root, tmp_path, (("CompiledSelectCases", 10),), timeout=60)


def test_compiled_delete_profiles(runtime_root: Path, tmp_path: Path) -> None:
    """Check Script.compileLastOutput? and sql_run for DELETE counts and reads after multiple writes.
    CompiledScript.deleteStep transports the filtered scan, including duplicates, NULLs and separate bindings."""
    check_module_chain(runtime_root, tmp_path, (("CompiledDeleteCases", 4),), timeout=60)
