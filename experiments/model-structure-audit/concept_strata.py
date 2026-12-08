"""Policy tables mapping `Belay.Sqlite.Model` declarations to the 11 concept strata."""

from __future__ import annotations

CONCEPTS: dict[int, str] = {
    1: "Bags", 2: "Certificates", 3: "Values", 4: "Syntax", 5: "Catalog",
    6: "Expressions", 7: "Resolution", 8: "Query", 9: "Mutation", 10: "Execution", 11: "Codec",
}
"""Target concept directories in bottom-up partial order."""

CODEC_MODULES = frozenset({
    "Belay.Sqlite.Model.Frontend.Codecs.Codec",
    "Belay.Sqlite.Model.Frontend.Codecs.Resolution",
    "Belay.Sqlite.Model.Frontend.Codecs.SyntaxJson",
    "Belay.Sqlite.Model.Queries.Preparation.Resolution",
    "Belay.Sqlite.Model.Values.Json.Resolution",
    "Belay.Sqlite.Model.Frontend.Embedding.ExecutionMessages",
    "Belay.Sqlite.Model.Schema.Rows.ExecutionMessages",
})
"""Modules belonging to the separate `Belay.Sqlite.Model.Codec` library target."""

DOMAIN_ANCHORS: dict[str, int] = {
    "Belay.Sqlite.Model.Bags.ND": 1,
    "Belay.Sqlite.Model.Bags.Bag": 1,
    "Belay.Sqlite.Model.Bags.Ranked": 1,
    "Belay.Sqlite.Model.Value": 3,
    "Belay.Sqlite.Model.Affinity": 3,
    "Belay.Sqlite.Model.Collation": 3,
    "Belay.Sqlite.Model.Identifier": 3,
    "Belay.Sqlite.Model.Counters": 3,
    "Belay.Sqlite.Model.CounterKind": 3,
    "Belay.Sqlite.Model.Syntax.Expr": 4,
    "Belay.Sqlite.Model.Syntax.Statement": 4,
    "Belay.Sqlite.Model.Resolved.Expr": 4,
    "Belay.Sqlite.Model.Resolved.Query": 4,
    "Belay.Sqlite.Model.Catalog": 5,
    "Belay.Sqlite.Model.CatalogTable": 5,
    "Belay.Sqlite.Model.Database": 5,
    "Belay.Sqlite.Model.Resolved.Fault": 6,
    "Belay.Sqlite.Model.Resolved.EvalContext": 6,
    "Belay.Sqlite.Model.Resolved.Expr.evaluate": 6,
    "Belay.Sqlite.Model.Resolved.Expr.eval": 6,
    "Belay.Sqlite.Model.Resolved.Expr.mayFailOn": 6,
    "Belay.Sqlite.Model.Resolved.Statement": 7,
    "Belay.Sqlite.Model.PrepareError": 7,
    "Belay.Sqlite.Model.ResolveContext": 7,
    "Belay.Sqlite.Model.ResolveState": 7,
    "Belay.Sqlite.Model.resolveStatement": 7,
    "Belay.Sqlite.Model.constantCellTraced": 7,
    "Belay.Sqlite.Model.assignedExpression": 7,
    "Belay.Sqlite.Model.Resolved.Query.results": 8,
    "Belay.Sqlite.Model.Resolved.Query.blockMeaning": 8,
    "Belay.Sqlite.Model.Database.checkRows": 8,
    "Belay.Sqlite.Model.Database.foreignKeyCheckRows": 8,
    "Belay.Sqlite.Model.Resolved.ExpressionRoot.answer": 8,
    "Belay.Sqlite.Model.LiteralData.upsertRun": 9,
    "Belay.Sqlite.Model.RowFrame": 9,
    "Belay.Sqlite.Model.runPrograms": 9,
    "Belay.Sqlite.Model.SqlState": 10,
    "Belay.Sqlite.Model.Connection": 10,
    "Belay.Sqlite.Model.Outcome": 10,
    "Belay.Sqlite.Model.Output": 10,
    "Belay.Sqlite.Model.SqlState.statementRun": 10,
    "Belay.Sqlite.Model.advance": 10,
}
"""Core types and entry functions pinned to their required concept directory."""

VALUES_SHARED_MODULES = frozenset({
    "Shared.Execution.Comparison", "Shared.Execution.Counters", "Shared.Execution.RowOrder",
    "Shared.Resolved.Operators", "Shared.Resolved.ScalarFunction", "Shared.Resolved.DateFunction",
    "Shared.Resolved.JsonFunction", "Shared.Resolved.ClockText", "Shared.Resolved.Profile",
    "Shared.Resolved.ReservedNames",
})
"""Value-level enum and ordering modules currently stored outside `Values/`."""

SYNTAX_SHARED_MODULES = frozenset({
    "Shared.Resolved.ForeignKeyAction", "Shared.Resolved.PragmaSource", "Shared.Resolved.QueryForm",
    "Shared.Resolved.ResolvedExprForm", "Queries.Evaluation.QueryForm", "Queries.Evaluation.PragmaSource",
})
"""Catalog-independent syntax and resolved-expression modules currently outside `Shared/Syntax/`."""

EXPRESSION_EVAL_MODULES = frozenset({
    "Queries.Evaluation.Arithmetic", "Queries.Evaluation.Comparison", "Queries.Evaluation.ExprEval",
    "Queries.Evaluation.ExprFault", "Queries.Evaluation.Functions", "Queries.Evaluation.Scalar",
    "Queries.Evaluation.Truth",
})
"""Single-row expression evaluation modules needed during statement preparation."""

RESOLUTION_EXTRA_MODULES = frozenset({
    "Frontend.Codecs.StatementAttr", "Frontend.Codecs.TracedAttr", "Shared.Resolved.CommonTableErrors",
    "Shared.Resolved.ConflictPolicy", "Shared.Resolved.Context", "Shared.Resolved.Restrictions",
    "Shared.Resolved.StatementCatalog", "Shared.Resolved.StatementPrepareError",
})
"""Resolution context, error, and attribute modules currently stored outside `Resolution/`."""


def is_example_module(module: str) -> bool:
    """Return True for compiled example and example-helper modules."""
    leaf = module.rsplit(".", 1)[-1]
    return leaf.endswith("Examples") or leaf == "ExampleSupport"


def natural_seed(name: str, module: str) -> int:
    """Preferred concept stratum from a declaration's semantic area before dependency clamping."""
    if module in CODEC_MODULES:
        return 11
    if name in DOMAIN_ANCHORS:
        return DOMAIN_ANCHORS[name]
    rel = module.removeprefix("Belay.Sqlite.Model.")
    if rel.startswith("Bags."):
        return 1
    if rel.startswith("Certificates."):
        return 2
    if rel.startswith(("Values.", "Shared.Values.", "Frontend.Grammar.")) or rel in VALUES_SHARED_MODULES:
        return 3
    if rel.startswith("Shared.Syntax.") or rel in SYNTAX_SHARED_MODULES:
        return 4
    if rel.startswith("Shared.Catalog."):
        return 5
    if rel in EXPRESSION_EVAL_MODULES:
        return 6
    if rel.startswith(("Resolution.", "Queries.Select.", "Queries.Preparation.")) or rel in RESOLUTION_EXTRA_MODULES:
        return 7
    if rel.startswith(("Queries.Evaluation.", "Queries.Steps.")):
        return 8
    if rel.startswith(("Schema.Writes.", "Schema.Triggers.", "Schema.ForeignKeys.", "Schema.Ddl.",
                       "Schema.Columns.", "Schema.Rows.", "Shared.Execution.ForeignKeyPhases",
                       "Shared.Execution.ForeignKeyWrites")):
        return 9
    return 10
