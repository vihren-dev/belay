"""Mutants of query semantics and resolution (ADR 0012, slice 1, "Testing").

ADR 0012 requires that each listed change of the query rules makes at least one
conformance case change its verdict, so that the suite is known to test each rule.
Each mutant is one text change in a copy of the model, which
`conformance.resolve_mutants.measure` builds and runs against the authored query
cases of `conformance.authored_queries`. A removed prepare error becomes a model
restriction or lets the query run, so the case no longer agrees.
"""

from conformance.resolve_mutants import SQLITE

COMPARISON = SQLITE + "Shared/Execution/Comparison.lean"
"""The Values level: the comparison of two values."""
OPERATORS = SQLITE + "Queries/Evaluation/Comparison.lean"
"""The Expressions level: the comparison operators and the collations."""
EVALUATION = SQLITE + "Queries/Evaluation/QueryEval.lean"
"""The Expressions and Queries levels: evaluation and the query steps."""
EXPRESSIONS = SQLITE + "Queries/Select/OperandForms.lean"
"""The resolution of query expressions."""
FORMS = SQLITE + "Queries/Select/ExprForms.lean"
"""The call and condition forms of expression resolution."""
TABLE_REFERENCES = SQLITE + "Queries/Preparation/TableReference.lean"
"""The resolution of the tables of FROM."""
ORDER_TERMS = SQLITE + "Queries/Select/QueryBodyTraced.lean"
"""The resolution of the ORDER BY terms of a query."""

RESULTS = SQLITE + "Queries/Evaluation/QueryResults.lean"
"""The records, the sort and the window of a query."""
GROUPING = SQLITE + "Queries/Select/QueryAggregates.lean"
"""The aggregates and the grouping terms of a query."""

COMPARISON_SOURCES = {COMPARISON, OPERATORS}
"""Model files whose edits change value representations or SQL comparison operators."""

RESOLUTION_SOURCES = {EXPRESSIONS, FORMS, TABLE_REFERENCES, ORDER_TERMS, GROUPING}
"""Model files whose query edits belong to the resolution suite."""


MUTANTS: dict[str, tuple[str, str, str]] = {
    "null_equals_null": (OPERATORS,
        "  | .is | .isNot =>\n    if left.isNull || right.isNull then truth ((left.isNull && right.isNull) == (operator == .is))\n"
        "    else truth (operator.holds (collation.compare left right))\n  | .eq | .ne",
        "  | .is | .isNot | .eq =>\n    if left.isNull || right.isNull then truth ((left.isNull && right.isNull) == (operator != .isNot))\n"
        "    else truth (operator.holds (collation.compare left right))\n  | .ne"),
    "integer_as_double": (COMPARISON,
        "  | .integer value => value * 2 ^ 1074", "  | .integer value => (realScaled (Float.ofInt value).toBits).getD 0"),
    "text_without_case": (COMPARISON,
        "  | .text bytes | .blob bytes => bytes",
        "  | .text bytes => bytes.map fun byte => if 65 ≤ byte ∧ byte ≤ 90 then byte + 32 else byte\n  | .blob bytes => bytes"),
    "descending_ignored": (EVALUATION,
        "if descending then collation.compare b a else collation.compare a b", "collation.compare a b"),
    "null_last_ascending": (EVALUATION,
        "if descending then collation.compare b a else collation.compare a b",
        "if descending then collation.compare b a\n  else if a.isNull != b.isNull then (if a.isNull then .gt else .lt) else collation.compare a b"),
    "count_counts_null": (EVALUATION,
        "    .integer ((choice.arrange rows).filter fun row => !(operand.eval context row).isNull).length",
        "    .integer (choice.arrange rows).length"),
    "extremum_over_null": (EVALUATION, "(values.filter (!·.isNull)).foldl", "values.foldl"),
    "empty_aggregate_no_row": (EVALUATION,
        "  if query.groupBy.isEmpty then [rows] else groups context query.groupBy rows",
        "  if query.groupBy.isEmpty then (if rows.isEmpty then [] else [rows]) else groups context query.groupBy rows"),
    "limit_one_too_high": (RESULTS, "window.take limit", "window.take (limit + 1)"),
    "offset_ignored": (RESULTS, "let window := sorted.drop query.offset", "let window := sorted"),
    "no_such_column": (EXPRESSIONS,
        "    | .error => throw (.prepare (.noSuchColumn name))", "    | .error => pure (.literal .null, none)"),
    "no_such_table": (TABLE_REFERENCES,
        "      throw (.noSuchTable reference.table)", "      throw (.value (.restriction path .systemTable))"),
    "no_misuse_of_aggregate": (FORMS,
        "  if misuse then .prepare (.misuseOfAggregate function)", "  if false then .prepare (.misuseOfAggregate function)"),
    "no_aggregate_in_group_by": (GROUPING,
        "if !term.aggregateCalls.isEmpty then throw (.prepare .aggregateInGroupBy)",
        "if !term.aggregateCalls.isEmpty then throw (.restriction [4, item] .groupByTerm)"),
    "no_order_by_out_of_range": (ORDER_TERMS,
        "| some (.error ()) => throw (.prepare (.orderByOutOfRange (item + 1) outputs.length))",
        "| some (.error ()) => throw (.restriction [4, item] .aggregateOrderBy)"),
    "no_group_by_out_of_range": (GROUPING,
        "else throw (.prepare (.groupByOutOfRange (item + 1) outputs.length))",
        "else throw (.restriction [4, item] .groupByTerm)"),
}
"""Each mutant: the file under `packages/`, the exact text it changes, and the
replacement. The names follow the list of ADR 0012, "Testing"."""

TARGETS: dict[str, tuple[str, ...]] = {
    "null_equals_null": ("compare-null-operands",), "integer_as_double": ("integer-real-exact",),
    "text_without_case": ("text-binary",), "descending_ignored": ("order-descending",),
    "null_last_ascending": ("order-storage-classes",), "count_counts_null": ("count-skips-null",),
    "extremum_over_null": ("min-max-skip-null",), "empty_aggregate_no_row": ("aggregate-empty-table",),
    "limit_one_too_high": ("limit-offset",), "offset_ignored": ("limit-offset",),
    "no_such_column": ("no-such-column",), "no_such_table": ("no-such-table",),
    "no_misuse_of_aggregate": ("aggregate-in-where",), "no_aggregate_in_group_by": ("aggregate-written-in-group-by",),
    "no_order_by_out_of_range": ("order-by-out-of-range",), "no_group_by_out_of_range": ("group-by-out-of-range",),
}
"""The authored case that each mutant changes: the case of
`conformance.authored_queries` that tests the rule. A mutant copy classifies only its
target, which keeps the measurement short."""

GUARDS: dict[str, str] = {
    "null_equals_null": "rule:Comparison.apply",
    "integer_as_double": "rule:Value.scaled",
    "text_without_case": "rule:Value.bytes",
    "descending_ignored": "rule:compareTerm",
    "null_last_ascending": "rule:compareTerm",
    "count_counts_null": "rule:Aggregate.eval",
    "extremum_over_null": "rule:extremum",
    "empty_aggregate_no_row": "rule:queryGroups",
    "limit_one_too_high": "rule:Query.results",
    "offset_ignored": "rule:Query.results",
    "no_such_column": "rule:identifierTraced",
    "no_such_table": "rule:resolveTableReferenceTraced",
    "no_misuse_of_aggregate": "rule:aggregateIssue",
    "no_aggregate_in_group_by": "rule:resolveGroupExpressionTraced",
    "no_order_by_out_of_range": "rule:resolveOrderTermTraced",
    "no_group_by_out_of_range": "rule:resolveGroupTermTraced",
}
"""What each mutant guards: `rule:` and the Lean declaration of its file that the mutant
changes. `conformance.mutant_guards` checks every entry."""
