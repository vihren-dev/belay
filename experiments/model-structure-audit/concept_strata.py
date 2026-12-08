"""Policy tables and pure declaration-DAG partitioner for the 11 `Belay.Sqlite.Model` concept strata."""

from __future__ import annotations

from typing import TypedDict

from graph_metrics import tarjan_sccs

CONCEPTS: dict[int, str] = {
    1: "Bags", 2: "Certificates", 3: "Values", 4: "Syntax", 5: "Catalog",
    6: "Expressions", 7: "Resolution", 8: "Query", 9: "Mutation", 10: "Execution", 11: "Codec",
}
"""Target concept directories in bottom-up partial order."""

CODEC_MODULES = frozenset({
    "Belay.Sqlite.Model.Frontend.Codecs.Codec", "Belay.Sqlite.Model.Frontend.Codecs.Resolution",
    "Belay.Sqlite.Model.Frontend.Codecs.SyntaxJson", "Belay.Sqlite.Model.Queries.Preparation.Resolution",
    "Belay.Sqlite.Model.Values.Json.Resolution", "Belay.Sqlite.Model.Frontend.Embedding.ExecutionMessages",
    "Belay.Sqlite.Model.Schema.Rows.ExecutionMessages",
})
"""Modules belonging to the separate `Belay.Sqlite.Model.Codec` library target."""

DOMAIN_ANCHORS: dict[str, int] = {
    "Belay.Sqlite.Model.Bags.ND": 1, "Belay.Sqlite.Model.Bags.Bag": 1, "Belay.Sqlite.Model.Bags.Ranked": 1,
    "Belay.Sqlite.Model.Value": 3, "Belay.Sqlite.Model.Value.store": 3, "Belay.Sqlite.Model.Row": 3,
    "Belay.Sqlite.Model.Affinity": 3, "Belay.Sqlite.Model.Collation": 3, "Belay.Sqlite.Model.Identifier": 3,
    "Belay.Sqlite.Model.Comparison": 3, "Belay.Sqlite.Model.ArithmeticOperator": 3,
    "Belay.Sqlite.Model.CompoundOperator": 3, "Belay.Sqlite.Model.Resolved.ScalarFunction": 3,
    "Belay.Sqlite.Model.Resolved.DateFunction": 3, "Belay.Sqlite.Model.Resolved.JsonFunction": 3,
    "Belay.Sqlite.Model.TimeKeyword": 3, "Belay.Sqlite.Model.Profile": 3,
    "Belay.Sqlite.Model.Counters": 3, "Belay.Sqlite.Model.Counts": 3, "Belay.Sqlite.Model.CounterKind": 3,
    "Belay.Sqlite.Model.Value.compare": 3, "Belay.Sqlite.Model.Resolved.rowOrder": 3,
    "Belay.Sqlite.Model.Syntax.Expr": 4, "Belay.Sqlite.Model.Syntax.Statement": 4,
    "Belay.Sqlite.Model.ConflictAlgorithm": 4, "Belay.Sqlite.Model.Syntax.ForeignKeyAction": 4,
    "Belay.Sqlite.Model.Resolved.Expr": 4, "Belay.Sqlite.Model.Resolved.Query": 4,
    "Belay.Sqlite.Model.Resolved.PragmaRows": 4, "Belay.Sqlite.Model.Resolved.ConflictPolicy": 4,
    "Belay.Sqlite.Model.Resolved.Expr.any": 4, "Belay.Sqlite.Model.Resolved.Expr.readsClock": 4,
    "Belay.Sqlite.Model.Resolved.Expr.readsClockHere": 4, "Belay.Sqlite.Model.Resolved.Expr.readsCounterHere": 4,
    "Belay.Sqlite.Model.Catalog": 5, "Belay.Sqlite.Model.CatalogTable": 5, "Belay.Sqlite.Model.CatalogTrigger": 5,
    "Belay.Sqlite.Model.CheckConstraint": 5, "Belay.Sqlite.Model.GeneratedColumn": 5, "Belay.Sqlite.Model.Database": 5,
    "Belay.Sqlite.Model.Truth": 6, "Belay.Sqlite.Model.Resolved.Fault": 6,
    "Belay.Sqlite.Model.Resolved.SubqueryRun": 6, "Belay.Sqlite.Model.Resolved.EvalContext": 6,
    "Belay.Sqlite.Model.Resolved.Expr.evaluate": 6, "Belay.Sqlite.Model.Resolved.Expr.eval": 6,
    "Belay.Sqlite.Model.Resolved.Expr.mayFailOn": 6, "Belay.Sqlite.Model.Resolved.Expr.mustFailOn": 6,
    "Belay.Sqlite.Model.Resolved.Statement": 7, "Belay.Sqlite.Model.PrepareError": 7,
    "Belay.Sqlite.Model.Scope": 7, "Belay.Sqlite.Model.ResolveContext": 7,
    "Belay.Sqlite.Model.ResolveState": 7, "Belay.Sqlite.Model.resolveStatement": 7,
    "Belay.Sqlite.Model.resolveInsert": 7, "Belay.Sqlite.Model.resolveUpdate": 7,
    "Belay.Sqlite.Model.resolveDelete": 7, "Belay.Sqlite.Model.resolveBodySelect": 7,
    "Belay.Sqlite.Model.resolveBodyStatement": 7, "Belay.Sqlite.Model.resolveProgram": 7,
    "Belay.Sqlite.Model.resolvePragma": 7, "Belay.Sqlite.Model.resolveAddColumn": 7,
    "Belay.Sqlite.Model.resolveStatement_createTable": 7, "Belay.Sqlite.Model.resolveStatement_begin": 7,
    "Belay.Sqlite.Model.resolveStatement_insert": 7, "Belay.Sqlite.Model.resolveStatement_update": 7,
    "Belay.Sqlite.Model.resolveStatement_delete": 7, "Belay.Sqlite.Model.resolveStatement_select": 7,
    "Belay.Sqlite.Model.constantCellTraced": 7, "Belay.Sqlite.Model.assignedExpression": 7,
    "Belay.Sqlite.Model.Resolved.Query.results": 8, "Belay.Sqlite.Model.Resolved.Query.blockMeaning": 8,
    "Belay.Sqlite.Model.Database.checkRows": 8, "Belay.Sqlite.Model.Database.foreignKeyCheckRows": 8,
    "Belay.Sqlite.Model.Resolved.ExpressionRoot.answer": 8,
    "Belay.Sqlite.Model.LiteralData.upsertRun": 9, "Belay.Sqlite.Model.RowFrame": 9, "Belay.Sqlite.Model.runPrograms": 9,
    "Belay.Sqlite.Model.SqlState": 10, "Belay.Sqlite.Model.Connection": 10, "Belay.Sqlite.Model.Clock": 10,
    "Belay.Sqlite.Model.Outcome": 10, "Belay.Sqlite.Model.Output": 10, "Belay.Sqlite.Model.Output.Permits": 10,
    "Belay.Sqlite.Model.SqlState.statementRun": 10, "Belay.Sqlite.Model.advance": 10,
    "Belay.Sqlite.Model.runSql": 10, "Belay.Sqlite.Model.runScriptPermits": 10,
    "Belay.Sqlite.Model.resolve": 10, "Belay.Sqlite.Model.resolveFrom": 10,
    "Belay.Sqlite.Model.resolveSchema": 10, "Belay.Sqlite.Model.resolveSchemaAndScript": 10,
    "Belay.Sqlite.Model.resolvedStepOutput": 10,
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
    "Shared.Catalog.ExprAny", "Queries.Evaluation.ExprAny", "Queries.Evaluation.ClockReads",
    "Shared.Execution.StatementCounterReads",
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
    "Shared.Resolved.Context", "Shared.Resolved.Restrictions", "Shared.Resolved.StatementCatalog",
    "Shared.Resolved.StatementPrepareError", "Schema.Ddl.StatementArms", "Schema.Dispatch.StatementArms",
    "Schema.Columns.Deletes", "Schema.Dispatch.Writes", "Schema.Dispatch.Updates",
})
"""Resolution context, error, and attribute modules currently stored outside `Resolution/`."""

EXECUTION_RESOLVER_ROOTS = frozenset({
    "resolve", "resolveFrom", "resolveSchema", "resolveSchemaAndScript", "resolvedStepOutput",
})
"""Multi-statement `Connection`/schema-script resolvers and execution step-output helpers owned by `Execution/`."""


class ExportedModule(TypedDict):
    """Module entry exported by `tools/theorem_dependency_exporter.lean`."""

    name: str
    imports: list[str]
    source: str | None
    sourceHash: str


class ExportedDecl(TypedDict):
    """Declaration entry exported by `tools/theorem_dependency_exporter.lean`."""

    name: str
    displayName: str
    module: str
    kind: str
    internal: bool
    selection: list[int] | None
    typeReferences: list[str]
    bodyReferences: list[str]


def is_example_module(module: str) -> bool:
    """Return True for compiled example and example-helper modules."""
    leaf = module.rsplit(".", 1)[-1]
    return leaf.endswith("Examples") or leaf == "ExampleSupport"


def is_statement_resolver_definition(name: str, kind: str) -> bool:
    """Return True for single-statement `resolve*` definitions, excluding `resolvedStepOutput*`,
    snake_case theorem auxiliaries (e.g. `resolvedStepOutput_query_source.match_3`), and multi-statement
    script resolvers (`resolve`, `resolveFrom`, `resolveSchema*`)."""
    head = name.removeprefix("Belay.Sqlite.Model.").split(".", 1)[0]
    return kind != "theorem" and head.startswith("resolve") and "_" not in head and head not in EXECUTION_RESOLVER_ROOTS


def natural_seed(name: str, module: str, kind: str = "definition") -> int:
    """Preferred concept stratum from a declaration's semantic area before dependency clamping."""
    if module in CODEC_MODULES:
        return 11
    if name in DOMAIN_ANCHORS:
        return DOMAIN_ANCHORS[name]
    if is_statement_resolver_definition(name, kind):
        return 7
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


def partition_declarations(decls: dict[str, ExportedDecl], adj: dict[str, list[str]]) -> dict[str, int]:
    """Assign each declaration SCC to one of the 11 concept strata and reject cross-concept cycles."""
    ceiling = {n: 11 for n in decls}
    for anchor, lvl in sorted(DOMAIN_ANCHORS.items(), key=lambda kv: kv[1]):
        if anchor in decls:
            ceiling[anchor] = min(ceiling[anchor], lvl)
            queue = [anchor]
            while queue:
                cur = queue.pop()
                for dep in adj[cur]:
                    if lvl < ceiling[dep]:
                        ceiling[dep] = lvl
                        queue.append(dep)
    sccs = tarjan_sccs(list(decls), adj)
    scc_of = {member: sid for sid, comp in enumerate(sccs) for member in comp}
    scc_lvl: dict[int, int] = {}
    for sid, comp in enumerate(sccs):
        ceil_val = min(ceiling[x] for x in comp)
        deps = [scc_lvl[scc_of[y]] for x in comp for y in adj[x] if scc_of[y] != sid]
        codecs = [11 for x in comp if decls[x]["module"] in CODEC_MODULES]
        floor_val = max([1, *(DOMAIN_ANCHORS.get(x, 1) for x in comp), *codecs, *deps])
        if floor_val > ceil_val:
            raise ValueError(f"Cross-concept cycle at {comp[0]}: floor {floor_val} > ceiling {ceil_val}; inspect its references.")
        scc_lvl[sid] = max(floor_val, min(ceil_val, max(natural_seed(x, decls[x]["module"], decls[x]["kind"]) for x in comp)))
    return {n: scc_lvl[scc_of[n]] for n in decls}
