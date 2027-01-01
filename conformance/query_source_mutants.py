"""Mutants of derived-source scope, column metadata and membership certainty (ADR 0019, D5)."""

from conformance.authored_queries import QueryCase
from conformance.authored_query_sources import TABLES
from conformance.authored_subqueries import COLUMN_TYPE, SUBQUERY
from conformance.resolve_mutants import DOMAIN, SQLITE

UNCERTAIN_JOIN = QueryCase(
    "source-limit-join-uncertain", TABLES,
    "SELECT x,y FROM (SELECT 1 AS x,b AS y FROM t LIMIT 1) JOIN u ON u.b=y;",
    (SUBQUERY, COLUMN_TYPE), ("derived-source", "limit", "join"),
)
"""A mutant-only witness. ADR 0035 models the frozen corpus's projection alone.
Joining on the uncertain column makes row survival depend on the LIMIT choice."""

MUTANTS: dict[str, tuple[str, str, str]] = {
    "cte_outer_scope_ignored": (DOMAIN + "Resolution/Select/SourceExpansion.lean",
        "        | some query => findCommonTable queries name fuel query.parent\n",
        "        | some query => none\n"),
    "cte_recursion_not_registered": (DOMAIN + "Resolution/Select/CommonTables.lean",
        "            recursive := state.recursive ++ [(index, copiedTerms.map Prod.snd)] }\n",
        "            recursive := state.recursive }\n"),
    "source_sibling_binding": (DOMAIN + "Resolution/Select/Subqueries.lean",
        "  let derived := around.sourceIndexes.contains index\n",
        "  let derived := false\n"),
    "source_affinity_lost": (DOMAIN + "Resolution/Select/DerivedColumns.lean",
        "    affinities := some (columns.map (·.affinity)),\n",
        "    affinities := some (columns.map (fun _ => none)),\n"),
    "source_collation_lost": (DOMAIN + "Resolution/Select/DerivedColumns.lean",
        "      { name := Identifier.ofString column.name, declaredType := column.declaredType, collation := column.collation },\n",
        "      { name := Identifier.ofString column.name, declaredType := column.declaredType, collation := .binary },\n"),
    "source_uncertainty_ignored": (SQLITE + "Query/Eval/PossibleSources.lean",
        "        sourceCertain := fixed && bound.windowCertain context source.rows bound.limit true && kept,\n",
        "        sourceCertain := true,\n"),
}
"""One exact change per mutant; each measurement builds only its changed classifier closure."""

TARGETS: dict[str, tuple[str, ...]] = {
    "cte_outer_scope_ignored": ("cte-forward",),
    "cte_recursion_not_registered": ("cte-recursive",),
    "source_sibling_binding": ("source-sibling-refused",),
    "source_affinity_lost": ("source-all-metadata",),
    "source_collation_lost": ("source-all-metadata",),
    "source_uncertainty_ignored": (UNCERTAIN_JOIN.name,),
}
"""Native source cases that distinguish each changed rule from the original model."""

GUARDS: dict[str, str] = {
    "cte_outer_scope_ignored": "rule:findCommonTable",
    "cte_recursion_not_registered": "rule:copyCommonTableQuery",
    "source_sibling_binding": "rule:subqueryScopeTraced",
    "source_affinity_lost": "rule:derivedScopeSource",
    "source_collation_lost": "rule:derivedScopeSource",
    "source_uncertainty_ignored": "rule:Query.subqueryRun",
}
"""The model declarations whose meaning each mutant checks."""
