module

public import Belay.Sqlite.Model.Resolution.Scope.ReadEnvironment
public import Belay.Sqlite.Model.Catalog.Exec -- shake: keep
public import Belay.Sqlite.Model.Forms.Exec -- shake: keep
public import Belay.Sqlite.Model.Resolution.Scope.Bindings
public import Belay.Sqlite.Model.Resolution.Scope.Errors
public import Belay.Sqlite.Model.Resolution.Scope.Restrictions
public import Belay.Sqlite.Model.Resolution.Scope.Traced
public import Belay.Sqlite.Model.Resolution.Select.DerivedColumns
public import Belay.Sqlite.Model.Resolution.Select.Sources
public import Belay.Sqlite.Model.Values.Exec -- shake: keep
import Belay.Sqlite.Model.Resolution.Scope.NameTrace -- shake: keep (Verso reference to NameTrace.settled)
import Belay.Sqlite.Model.Resolution.Select.CompoundQueries
import Belay.Sqlite.Model.Resolution.Select.QueryBody
import Belay.Sqlite.Model.Resolution.Select.ResultColumns
import Belay.Sqlite.Model.Resolution.Select.SourceExpansion

public section

set_option doc.verso true

/-! Enclosing scopes and source expansion for indexed subqueries (ADR 0019, D5). -/

namespace Belay.Sqlite.Model

/-- One query of a statement before resolution resolves its body: its scope, its pending
sources, the number of outer cells, and the aliases that its {lit}`WHERE` may name, of the
queries around it and of itself. -/
structure QueryScope where
  /-- The scope of the query, enclosed by those of the queries around it. -/
  scope : Scope
  /-- The sources of {lit}`FROM` whose expressions are not resolved yet. -/
  pending : List PendingSource
  /-- The number of cells of the queries around it. -/
  outer : Nat
  /-- The aliases of the result columns of the queries around it. -/
  outerAliases : List Identifier
  /-- The aliases of its own result columns and of the queries around it. -/
  aliases : List Identifier

/-- The scope of a write's table or of no table, as the scope of the statement around its
subqueries: no pending sources, outer cells or aliases. -/
def QueryScope.ofScope (scope : Scope) : QueryScope :=
  { scope, pending := [], outer := 0, outerAliases := [], aliases := [] }

/-- The indexed derived sources of a query, in FROM order. -/
def QueryScope.sourceIndexes (query : QueryScope) : List Nat :=
  query.pending.filterMap fun source => match source.item with
    | .subquery index _ => some index
    | .table _ | .initialTable _ | .each .. | .pragma _ => none

/-- The scope of subquery {lit}`index` in the scope of the query around it: the sources of its
{lit}`FROM` placed after the cells of that query, then the error of its {lit}`*` and {lit}`x.*`
({name}`starIssue`). A derived source can read enclosing queries, but not sources or aliases
of the query that uses it as a source. Paths start at {lit}`[field, index]`. Optional {lit}`columnNames` carry explicit output
names of expanded CTE/view uses; use the empty default for ordinary derived sources.
A root listed in {lit}`viewRoots` hides ordinary caller names and aliases while
retaining trigger names and every cell position. Leave it empty without views. The optional {lit}`initial` is
the catalog of the initial database of a two-state query; leave it none otherwise. The occurrences
are those of the sources of {lit}`FROM` ({name}`resolveSourcesTraced`) at the paths of the subquery. -/
def subqueryScopeTraced (catalog : Catalog) (field : Nat) (around : QueryScope) (index : Nat) (subquery : Syntax.Subquery)
    (subqueries : List Syntax.Subquery := []) (columnNames : List (Nat × List Identifier) := [])
    (viewRoots : List (Nat × Identifier) := []) (initial : Option Catalog := none)
    (env : ReadEnvironment := {}) :
    Traced SourceIssue QueryScope := do
  let derived := around.sourceIndexes.contains index
  let outer := if derived then (around.scope.filter (·.depth > 0)).map
    (fun source => { source with depth := source.depth - 1 }) else around.scope
  let stored := (viewRoots.lookup index).isSome
  let outer := if stored then Scope.forStoredView outer else outer
  let aliases := if stored then [] else if derived then around.outerAliases else around.aliases
  let width := if derived then around.outer else around.scope.columns.length
  let (pending, inner) ←
    if (subqueries.drop (index + 1)).isEmpty then
      Traced.under [field, index] (resolveSourcesTraced catalog subquery.source subquery.joins width (initial := initial) (env := env))
    else
      resolveSourcesTraced catalog subquery.source subquery.joins width
        (fun child => sourceExpansion catalog field subqueries (some index) child columnNames initial env) [field, index] initial env
  let scope := Scope.enclose outer inner
  if let some issue := starIssue scope subquery.columns then throw (.value (issue.under [field, index]))
  pure { scope, pending, outer := width, outerAliases := aliases,
         aliases := (resultAliases scope subquery.columns).filterMap id ++ aliases }

/-- The scope of subquery {lit}`index` in the scope of the query around it:
{name}`subqueryScopeTraced` without its occurrences. -/
def subqueryScope (catalog : Catalog) (field : Nat) (around : QueryScope) (index : Nat) (subquery : Syntax.Subquery)
    (subqueries : List Syntax.Subquery := []) (columnNames : List (Nat × List Identifier) := [])
    (viewRoots : List (Nat × Identifier) := []) (initial : Option Catalog := none)
    (env : ReadEnvironment := {}) :
    Except SourceIssue QueryScope :=
  (subqueryScopeTraced catalog field around index subquery subqueries columnNames viewRoots initial env).drop

/-- The scopes of the subqueries, in the order of the list, around the statement's query or
write {lit}`main`, whose compound is {lit}`compound`: each in the order of {name}`scopeOrder`
({name}`subqueryScopeTraced`), around the statement's query or an earlier subquery. A subquery whose
parent is a later one or is not visited, and a subquery under a compound that is not one of its
terms, such as a subquery in the compound's {lit}`ORDER BY`, are
{name}`RestrictionKind.subqueryHere`. The optional {lit}`columnNames` preserve explicit
CTE/view output names while each body keeps its own aliases. Optional {lit}`viewRoots`
identify stored definitions whose caller names are hidden. The optional {lit}`initial` is the catalog of the
initial database of a two-state query. The occurrences are those of the subqueries in the order
of their scopes. -/
def subqueryScopesTraced (catalog : Catalog) (field : Nat) (main : QueryScope) (compound : Option Syntax.Compound)
    (subqueries : List Syntax.Subquery) (columnNames : List (Nat × List Identifier) := [])
    (viewRoots : List (Nat × Identifier) := []) (initial : Option Catalog := none)
    (env : ReadEnvironment := {}) :
    Traced SourceIssue (List QueryScope) := do
  let found ← Traced.foldAll (fun found index => do
    let refused := SourceIssue.value (.restriction [field, index] .subqueryHere)
    let some subquery := subqueries[index]? | throw refused
    let around? := match subquery.parent with
      | none => some main
      | some parent => if parent < index then List.lookup parent found else none
    match around?, (compoundOf compound subqueries subquery.parent).all (·.terms.contains index) with
    | some around, true => pure (found ++ [(index, ← subqueryScopeTraced catalog field around index subquery subqueries columnNames viewRoots initial env)])
    | some _, false | none, true | none, false => throw refused) []
    (scopeOrder compound subqueries (subqueries.length + 1) none)
  Traced.mapAll (fun index => match List.lookup index found with
    | some scope => pure scope
    | none => throw (.value (.restriction [field, index] .subqueryHere))) (List.range subqueries.length)

/-- The scopes of the subqueries: {name}`subqueryScopesTraced` without its occurrences. -/
def subqueryScopes (catalog : Catalog) (field : Nat) (main : QueryScope) (compound : Option Syntax.Compound)
    (subqueries : List Syntax.Subquery) (columnNames : List (Nat × List Identifier) := [])
    (viewRoots : List (Nat × Identifier) := []) (initial : Option Catalog := none)
    (env : ReadEnvironment := {}) :
    Except SourceIssue (List QueryScope) :=
  (subqueryScopesTraced catalog field main compound subqueries columnNames viewRoots initial env).drop

/-! Resolution of the subqueries of a statement (ADR 0018, D1). The scopes go outward-in:
the statement's query or write, then each subquery in the order in which SQLite finds its tables
({name}`Belay.Sqlite.Model.scopeOrder`), enclosed by the scope of the query around it
({name}`Belay.Sqlite.Model.Scope.enclose`), with its cells after the outer cells. The bodies follow their dependencies, derived sources before the containing query
and each expression subquery before its containing expressions,
because an expression needs the shapes of the subqueries that it names
({name}`Belay.Sqlite.Model.SubqueryShape`). A compound subquery (ADR 0019, D3) has its terms after
it, so their bodies come before its own; the terms of a compound go from right to left, as
SQLite resolves them. An issue of subquery {lit}`i` is at the path
{lit}`[field, i]` and the path within its clauses, where {lit}`field` is the child of the
statement's syntax that holds its subqueries: 8 for {lit}`SELECT`. -/

/-- The shape of a resolved subquery ({name}`SubqueryShape`): the query around it, its number
of result columns, the affinity, FLEXNUM flag, collations and declared-type origin of its first result
column, and the lowest cell that it or a subquery that it names reads. -/
def subqueryShape (scope : Scope) (shapes : SubqueryShapes) (subquery : Syntax.Subquery) (query : Resolved.Query)
    (affinity : Option Affinity) : SubqueryShape :=
  let (explicitCollation, columnCollation) := firstCollations scope subquery.columns
  { parent := subquery.parent, columns := query.columns.length, affinity, explicitCollation, columnCollation,
    originType := (resultOriginTypes scope shapes subquery.columns).head?.join,
    flexibleNumeric := (resultFlexibleNumerics scope shapes subquery.columns).head?.getD false,
    lowest := query.expressions.foldl (fun lowest expression => minPosition lowest (expression.lowestRead shapes))
      (query.sources.foldl (fun lowest source => match source.source with
        | .subquery index _ => minPosition lowest ((shapes.find index).bind (·.lowest))
        | .table _ | .rowidTable _ | .initialTable _ | .each .. | .pragma _ => lowest) none) }

/-- The order of body resolution: derived sources in FROM order, then expression subqueries
in written order, each after its own children; compound terms go right to left. The bounded
walk follows the existing indexed parent relation and does not change evaluation order. -/
def subqueryBodyOrder (main : QueryScope) (compound : Option Syntax.Compound)
    (scopes : List QueryScope) (subqueries : List Syntax.Subquery) : Nat → Option Nat → List Nat
  | 0, _ => []
  | fuel + 1, parent =>
    let children := (List.range subqueries.length).filter fun index =>
      (subqueries[index]?.map (·.parent)) == some parent
    if children.isEmpty then [] else
    let sources := ((parent.bind (scopes[·]?)).getD main).sourceIndexes
    let ordered := match compoundOf compound subqueries parent with
      | some terms => terms.terms.reverse
      | none => (sources ++ children).eraseDups
    ordered.flatMap fun child =>
      subqueryBodyOrder main compound scopes subqueries fuel (some child) ++ [child]

/-- Refresh a query scope after its derived sources resolve. Their column types also rebuild
USING/NATURAL equalities. The outer sources retain their existing cell positions and depths. A
refreshed scope records the occurrences of its sources again, now with the columns of the derived
sources; the later record of a path replaces the earlier one ({name}`NameTrace.settled`). -/
def QueryScope.refreshTraced (catalog : Catalog) (shapes : List SubqueryShape) (query : Syntax.Subquery)
    (around : QueryScope) (initial : Option Catalog := none)
    (env : ReadEnvironment := {}) : Traced ValueIssue QueryScope := do
  let scope := around.scope.refreshSources shapes
  if scope = around.scope then pure around else do
    let callback := fun index => match shapes[index]?.bind (·.source) with
      | some source => Except.ok source
      | none => Except.error (SourceIssue.value (.restriction [] .subqueryHere))
    let sources := resolveSourcesTraced catalog query.source query.joins around.outer callback [] initial env
    let (pending, inner) ← sources.mapError fun
      | .value issue => issue
      | .noSuchTable name => .prepare (.noSuchSource name)
    pure { around with pending, scope := scope.filter (·.depth > 0) ++ inner }

/-- Refresh a query scope after its derived sources resolve: {name}`QueryScope.refreshTraced`
without its occurrences. -/
def QueryScope.refresh (catalog : Catalog) (shapes : List SubqueryShape) (query : Syntax.Subquery)
    (around : QueryScope) (initial : Option Catalog := none)
    (env : ReadEnvironment := {}) : Except ValueIssue QueryScope :=
  (around.refreshTraced catalog shapes query initial env).drop

/-- Resolve each body after its dependencies, using the existing query and compound resolvers.
Returned queries and shapes retain their syntax indexes. A FROM source adds the metadata of
all its output columns to its shape; expression subqueries keep first-column metadata only.
Each body issue is located at its subquery's syntax path. Optional {lit}`columnNames`
retain explicit CTE/view names without changing the expressions inside the body.
For {lit}`viewRoots`, resolve the expressions before checking the declared column count.
The optional {lit}`initial` is the catalog of the initial database of a two-state query. -/
def resolveSubqueryBodiesTraced (dqs : Bool) (catalog : Catalog) (field : Nat) (main : QueryScope)
    (compound : Option Syntax.Compound) (scopes : List QueryScope) (subqueries : List Syntax.Subquery)
    (columnNames : List (Nat × List Identifier) := []) (viewRoots : List (Nat × Identifier) := [])
    (initial : Option Catalog := none)
    (env : ReadEnvironment := {}) :
    Traced ValueIssue (List Resolved.Query × List SubqueryShape) := do
  let missing : SubqueryShape :=
    { parent := some subqueries.length, columns := 0,
      affinity := none, explicitCollation := none, columnCollation := none, lowest := none }
  let emptyQuery : Resolved.Query :=
    { sources := [], filter := none, aggregate := false,
      groupBy := [], columns := [], names := [], orderBy := [], offset := 0, limit := none }
  let found ← Traced.foldAll
    (fun found index => do
      let shapes := (List.range subqueries.length).map fun index =>
        ((List.lookup index found).map Prod.snd).getD missing
      let queries := (List.range subqueries.length).map fun index =>
        ((List.lookup index found).map Prod.fst).getD emptyQuery
      let refreshed := scopes.map fun scope => { scope with scope := scope.scope.refreshSources shapes }
      let body : Traced ValueIssue (Resolved.Query × SubqueryShape) := do
        let some subquery := subqueries[index]? | throw (.restriction [] .subqueryHere)
        let some around := scopes[index]? | throw (.restriction [] .subqueryHere)
        let around ← around.refreshTraced catalog shapes subquery initial env
        let current : SubqueryShapes :=
          { current := some index, later := shapes.drop (index + 1), outer := around.outer }
        let (query, shape, columns) ← match subquery.compound with
          | some compound => do
            let terms ← compoundTerms 0 (some index) compound (refreshed.map QueryScope.scope)
              subqueries queries shapes
            let (query, shape) ← resolveCompoundBodyTraced dqs around.outer subquery compound terms
            pure (query, shape, compoundSourceColumns (terms.map fun term =>
              resultSourceColumns term.scope term.shapes term.written.columns term.query.names))
          | none => do
            let (query, affinity) ← resolveQueryBodyTraced dqs around.scope current around.outerAliases around.pending subquery
            pure (query, subqueryShape around.scope current subquery query affinity,
              resultSourceColumns around.scope current subquery.columns query.names)
        if let some name := viewRoots.lookup index then
          if let some names := columnNames.lookup index then
            if shape.columns != names.length then
              throw (.prepare (.view (.columns name names.length shape.columns)))
        let isSource := match subquery.parent with
          | none => main.sourceIndexes.contains index
          | some parent => (scopes[parent]?).any (·.sourceIndexes.contains index)
        let shape ← if !isSource then pure shape else do
          let expanded : ScopeSource ← Traced.lift ((sourceExpansion catalog field subqueries subquery.parent index
              columnNames initial env).mapError fun
            | .value issue => issue
            | .noSuchTable name => .prepare (.noSuchSource name))
          let columns := (columns.zip expanded.columns).map fun (column, named) =>
            { column with name := named.name.text }
          pure { shape with source := some (derivedScopeSource index none columns) }
        if let some issue := compoundColumnsIssue (compoundOf compound subqueries subquery.parent)
            index shape.columns 0 shapes then throw issue
        pure (query, shape)
      let resolved ← Traced.under [field, index] body
      pure ((index, resolved) :: found)) []
    (subqueryBodyOrder main compound scopes subqueries (subqueries.length + 1) none)
  let resolved ← Traced.mapAll (fun index =>
    match List.lookup index found with
    | some resolved => pure resolved
    | none => throw (.restriction [field, index] .subqueryHere)) (List.range subqueries.length)
  pure (resolved.map Prod.fst, resolved.map Prod.snd)

/-- Resolve each body after its dependencies: {name}`resolveSubqueryBodiesTraced` without its
occurrences. -/
def resolveSubqueryBodies (dqs : Bool) (catalog : Catalog) (field : Nat) (main : QueryScope)
    (compound : Option Syntax.Compound) (scopes : List QueryScope) (subqueries : List Syntax.Subquery)
    (columnNames : List (Nat × List Identifier) := []) (viewRoots : List (Nat × Identifier) := [])
    (initial : Option Catalog := none)
    (env : ReadEnvironment := {}) : Except ValueIssue (List Resolved.Query × List SubqueryShape) :=
  (resolveSubqueryBodiesTraced dqs catalog field main compound scopes subqueries columnNames viewRoots initial env).drop

/-- Resolve the subqueries of a statement around whose own expressions is {lit}`main`: their
scopes ({name}`subqueryScopesTraced`), then their bodies ({name}`resolveSubqueryBodiesTraced`), with the
statement's syntax holding them at child {lit}`field`. Explicit CTE names use
{lit}`columnNames`; its empty default keeps ordinary derived-source names.
The optional {lit}`viewRoots` identify stored definitions for scope and count checks. -/
def resolveSubqueriesTraced (dqs : Bool) (catalog : Catalog) (field : Nat) (main : QueryScope)
    (subqueries : List Syntax.Subquery) (columnNames : List (Nat × List Identifier) := []) (viewRoots : List (Nat × Identifier) := [])
    (initial : Option Catalog := none)
    (env : ReadEnvironment := {}) :
    Traced SourceIssue (List Resolved.Query × List SubqueryShape) := do
  let scopes ← subqueryScopesTraced catalog field main none subqueries columnNames viewRoots initial env
  (resolveSubqueryBodiesTraced dqs catalog field main none scopes subqueries columnNames viewRoots initial env).mapError .value

/-- The queries and shapes of the subqueries of a statement: {name}`resolveSubqueriesTraced`
without its occurrences. -/
def resolveSubqueries (dqs : Bool) (catalog : Catalog) (field : Nat) (main : QueryScope)
    (subqueries : List Syntax.Subquery) (columnNames : List (Nat × List Identifier) := []) (viewRoots : List (Nat × Identifier) := [])
    (initial : Option Catalog := none)
    (env : ReadEnvironment := {}) :
    Except SourceIssue (List Resolved.Query × List SubqueryShape) :=
  (resolveSubqueriesTraced dqs catalog field main subqueries columnNames viewRoots initial env).drop

end Belay.Sqlite.Model
