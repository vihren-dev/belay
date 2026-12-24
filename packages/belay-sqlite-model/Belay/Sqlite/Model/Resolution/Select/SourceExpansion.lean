module

public import Belay.Sqlite.Model.Resolution.Scope.ReadEnvironment
public import Belay.Sqlite.Model.Catalog.Exec -- shake: keep
public import Belay.Sqlite.Model.Forms.Exec -- shake: keep
public import Belay.Sqlite.Model.Resolution.Scope.Bindings
public import Belay.Sqlite.Model.Resolution.Scope.Errors
public import Belay.Sqlite.Model.Resolution.Scope.NameTrace
public import Belay.Sqlite.Model.Resolution.Scope.Restrictions
public import Belay.Sqlite.Model.Resolution.Scope.Traced
public import Belay.Sqlite.Model.Resolution.Select.DerivedColumns
public import Belay.Sqlite.Model.Values.Exec -- shake: keep
import Belay.Sqlite.Model.Resolution.Select.CompoundQueries
import Belay.Sqlite.Model.Resolution.Select.Sources
import Belay.Sqlite.Model.Resolution.Select.SyntaxExpressions

public section

set_option doc.verso true

/-! Expand query-source names and stars before resolving expression names (ADR 0019, D5).
This uses the same source resolver as a table query. The later body pass replaces these
name-only columns with their resolved affinities and collations. -/

namespace Belay.Sqlite.Model

/-- Output names before expression resolution: aliases and written expression names, or the
expanded column names of stars. These names determine the columns of a derived source. -/
def sourceOutputNames (scope : Scope) (results : List Syntax.ResultColumn) : List String :=
  results.flatMap fun
    | .star => scope.visible.map (·.2.name.text)
    | .sourceStar name => ((scope.starColumns? name).getD []).map (·.2.name.text)
    | .expression value alias text => [(alias.map (·.text)).getD (value.writtenName.getD text.text)]

/-- Name-only columns for a derived source. Duplicate names follow {name}`derivedNames`;
a random suffix is the restriction {name}`RestrictionKind.sourceColumnName`. The path locates
the result columns of the source query. Explicit CTE/view columns replace only these output names;
they do not change aliases inside the body. Use the default absent list for ordinary derived
sources. Affinity and collation are filled after resolution. -/
def expandedSource (index : Nat) (path : List Nat) (scope : Scope) (results : List Syntax.ResultColumn)
    (names : List String) («given» : Option (List Identifier) := none) : Except SourceIssue ScopeSource := do
  let (scope, results, names) : Scope × List Syntax.ResultColumn × List String := match given with
    | none => (scope, results, names)
    | some columns => ([], columns.map (fun name => Syntax.ResultColumn.expression .null (some name) name.text),
        columns.map (·.text))
  let some names := derivedNames scope results names |
    throw (.value (.restriction (path ++ [0]) .sourceColumnName))
  pure (derivedScopeSource index none (names.map fun name =>
    { name, affinity := none, collation := .binary, types := (true, true) }))

/-- Expand one indexed query's sources and stars, without resolving expression names.
The fuel bounds nesting by the statement's number of subqueries. A compound expands its
terms right to left, but its column names come from the left-most term. A source may name
only a later query with this query as parent, as the frontend records it. {lit}`columnNames`
gives the explicit output names of expanded CTE/view uses; use its empty default otherwise. The optional
{lit}`initial` is the catalog of the initial database of a two-state query ({name}`resolveReference`). -/
def expandQuerySources (catalog : Catalog) (field : Nat) (subqueries : List Syntax.Subquery)
    (columnNames : List (Nat × List Identifier) := []) (initial : Option Catalog := none)
    (env : ReadEnvironment := {}) :
    Nat → Nat → Except SourceIssue (Scope × List Syntax.ResultColumn × List String)
  | 0, index => .error (.value (.restriction [field, index] .subqueryHere))
  | fuel + 1, index => do
    let refused := SourceIssue.value (.restriction [field, index] .subqueryHere)
    let some query := subqueries[index]? | throw refused
    match query.compound with
    | some compound =>
      let terms ← compound.terms.reverse.mapM fun child => do
        if child ≤ index || (subqueries[child]?.map (·.parent)) != some (some index) then throw refused
        expandQuerySources catalog field subqueries columnNames initial env fuel child
      let some first := terms.getLast? | throw refused
      pure first
    | none =>
      let (_, scope) ← resolveSources catalog query.source query.joins 0 (fun child => do
        if child ≤ index || (subqueries[child]?.map (·.parent)) != some (some index) then throw refused
        let (scope, results, names) ← expandQuerySources catalog field subqueries columnNames initial env fuel child
        expandedSource child [field, child] scope results names (columnNames.lookup child)) [field, index] initial env
      if let some issue := starIssue scope query.columns then throw (.value (issue.under [field, index]))
      pure (scope, query.columns, sourceOutputNames scope query.columns)

/-- The source callback for the query at {lit}`parent`, or the statement's query when absent.
It checks the indexed-parent relation before expanding names. The optional name overrides
come from expanded CTE/view definitions; the empty default keeps derived-query names. The optional
{lit}`initial` is the catalog of the initial database of a two-state query. -/
def sourceExpansion (catalog : Catalog) (field : Nat) (subqueries : List Syntax.Subquery)
    (parent : Option Nat) (index : Nat) (columnNames : List (Nat × List Identifier) := [])
    (initial : Option Catalog := none)
    (env : ReadEnvironment := {}) : Except SourceIssue ScopeSource := do
  if subqueries.isEmpty then throw (.value (.restriction [] .subqueryHere))
  if (subqueries[index]?.map (·.parent)) != some parent || parent.any (index ≤ ·) then
    throw (.value (.restriction [field, index] .subqueryHere))
  let (scope, results, names) ← expandQuerySources catalog field subqueries columnNames initial env (subqueries.length + 1) index
  expandedSource index [field, index] scope results names (columnNames.lookup index)

/-- Refresh derived columns from already resolved source bodies while retaining placement,
qualification and merged-column rules. Catalog and function sources remain unchanged. -/
def Scope.refreshSources (scope : Scope) (shapes : List SubqueryShape) : Scope :=
  if shapes.all (·.source.isNone) then scope else scope.map fun source =>
    match (source.queryIndex.bind (fun index => shapes[index]?)).bind (·.source) with
    | none => source
    | some resolved => { source with
        columns := resolved.columns, affinities := resolved.affinities,
        originTypes := resolved.originTypes, flexibleNumeric := resolved.flexibleNumeric }

/-! Lexical WITH names over the existing indexed query list. Lookup includes forward
definitions in the same clause. Column bindings remain a separate, per-use query scope. -/

/-- The query indexes that declare a WITH name in {lit}`owner`'s scope, in written order.
Use {lean}`(none : Option Nat)` for definitions attached to the statement itself. -/
def commonTablesIn (queries : List Syntax.Subquery) (owner : Option Nat) : List Nat :=
  (List.range queries.length).filter fun index =>
    (queries[index]?).any fun query => query.parent == owner && query.commonTable.isSome

/-- Find a CTE by its case-insensitive name, starting at the query's own WITH clause
and then walking its written parents. The bound is the number of syntax queries plus one;
it prevents a malformed parent cycle from making lookup diverge. -/
def findCommonTable (queries : List Syntax.Subquery) (name : Identifier) :
    Nat → Option Nat → Option Nat
  | 0, _ => none
  | fuel + 1, owner =>
    match (commonTablesIn queries owner).find? fun index =>
        ((queries[index]?).bind (·.commonTable)).any (·.name.folded == name.folded) with
    | some index => some index
    | none => match owner with
      | none => none
      | some index => match queries[index]? with
        | none => none
        | some query => findCommonTable queries name fuel query.parent

/-- The first repeated CTE name in one WITH clause, including unused definitions.
Names in nested clauses can shadow outer names and do not conflict with them. -/
def duplicateCommonTable (queries : List Syntax.Subquery) : Option CommonTableError :=
  (List.range queries.length).findSome? fun index => do
    let query ← queries[index]?
    let definition ← query.commonTable
    if (queries.take index).any fun earlier => earlier.parent == query.parent &&
        earlier.commonTable.any (·.name.folded == definition.name.folded) then
      some (.duplicate definition.name)
    else none

/-! Storage for per-use copies of CTE and stored-view queries. Every copied query retains its original
syntax index for diagnostics, and an explicit output list changes source metadata only. -/

/-- An empty query used while reserving indexes before their bodies are copied.
Resolution receives the list only after every reservation has been filled. -/
def commonTablePlaceholder : Syntax.Subquery :=
  { columns := [], source := none, joins := [], filter := none, groupBy := [],
    orderBy := [], limit := none, offset := none, parent := none }

/-- The copied queries of one statement and the data needed by source resolution.
Use the empty default before expanding the statement. -/
structure CommonTableCopies where
  /-- The new indexed query list, with parents reserved before children. -/
  queries : Array Syntax.Subquery := #[]
  /-- The original syntax index of each copied query, for restriction spans. -/
  origins : Array Nat := #[]
  /-- Filled reservations; an unfilled slot must never reach resolution. -/
  filled : List Nat := []
  /-- Explicit output names for copied CTEs and views that declare them. -/
  columnNames : List (Nat × List Identifier) := []
  /-- Recursive CTE copies and their recursive arms, retained only for preparation. -/
  recursive : List (Nat × List Nat) := []
  /-- Stored-view roots and their declared names. These roots hide ordinary caller
  names and check explicit column counts after resolving their bodies. -/
  viewRoots : List (Nat × Identifier) := []
  /-- SQL use sites for queries copied from stored definitions. Restrictions in
  those definitions point at the use, since the current SQL text has no body. -/
  viewUsePaths : List (Nat × List Nat) := []
  /-- The kind of each copy of a stored view or of a {lit}`WITH` definition, and the catalog position of
  the view, for the name trace: the source that uses the copy is a derived table to the resolver. -/
  definitionKinds : List (Nat × SourceKind × Option ObjectRef) := []

/-- Make stored-view identities available to column binding before
recording the final trace of a copied query. -/
def CommonTableCopies.environment (copies : CommonTableCopies) (env : ReadEnvironment) : ReadEnvironment :=
  if env.catalogs.isNone then env else
  { env with views := copies.definitionKinds.filterMap fun (index, _, ref) => ref.map (index, ·) }

/-- The expansion computation: state updates with the existing source errors. It records the names
that it decides on the way, which the caller keeps only when the expansion fails. -/
abbrev CommonTableCopyM := StateT CommonTableCopies (Traced SourceIssue)

/-- Reserve a query index before copying its descendants and retain its written origin. -/
def reserveCommonTableQuery (origin : Nat) : CommonTableCopyM Nat := do
  let state ← get
  let index := state.queries.size
  set { state with
    queries := state.queries.push commonTablePlaceholder
    origins := state.origins.push origin }
  return index

/-- Fill one reserved query with its copied body. -/
def fillCommonTableQuery (index : Nat) (query : Syntax.Subquery) : CommonTableCopyM Unit :=
  modify fun state => { state with
    queries := state.queries.set! index query
    filled := index :: state.filled }

/-- Map an expanded query's restriction path back to the written definition.
Stored nodes point at their SQL use sites; paths outside the indexed query list are unchanged. -/
def CommonTableCopies.originalPath (copies : CommonTableCopies) (field : Nat) : List Nat → List Nat
  | first :: index :: rest =>
    if first == field then
      (copies.viewUsePaths.lookup index).getD (first :: copies.origins[index]?.getD index :: rest)
    else first :: index :: rest
  | path => path

/-- The source as the written statement sees it: the use of a copy of a stored view or of a {lit}`WITH`
definition has the kind of the definition, not the kind of the derived table that the resolver reads. -/
def CommonTableCopies.originalSource (copies : CommonTableCopies) (source : SourceRef) : SourceRef :=
  match source.kind, source.query.bind (fun index => copies.definitionKinds.lookup index) with
  | .derivedTable, some (kind, ref) =>
    { source with kind, position := ref.map (·.position), origin := (ref.map (·.origin)).getD source.origin }
  | .derivedTable, none | .baseTable, _ | .initialTable, _ | .storedView, _ | .commonTable, _
  | .tableFunction, _ | .proposedRow, _ | .triggerRow, _ => source

/-- Move an occurrence of a copied query back to the written statement, as
{name}`CommonTableCopies.originalPath` does for a restriction, and give the sources the kind of their
definition ({name}`CommonTableCopies.originalSource`). A name inside the copy of a stored view
points at the use site of the view and is no longer exact, because the text of the view is not part of
the statement. -/
def CommonTableCopies.originalOccurrence (copies : CommonTableCopies) (field : Nat)
    (occurrence : NameOccurrence) : NameOccurrence :=
  let occurrence := { occurrence with result := occurrence.result.mapSources copies.originalSource }
  match occurrence.path with
  | first :: index :: _ =>
    if first == field && (copies.viewUsePaths.lookup index).isSome then
      { occurrence with path := (copies.viewUsePaths.lookup index).getD occurrence.path, exact := false }
    else { occurrence with path := copies.originalPath field occurrence.path }
  | _ => occurrence

/-- The records of the names that the used {lit}`WITH` definitions declare, at the definitions as written
(child 12 of the query, child 0 the name and child 1 the explicit columns): a declaration for each
definition that a source uses, once, in the order of the definitions. A definition that no source uses is
never copied, so it has no record. -/
def CommonTableCopies.declarations (copies : CommonTableCopies) (field : Nat)
    (written : List Syntax.Subquery) : NameTrace :=
  let used := (copies.definitionKinds.filter fun (_, kind, _) => kind == .commonTable).filterMap
    fun (index, _, _) => copies.origins[index]?
  written.zipIdx.flatMap fun (query, origin) => match query.commonTable with
    | none => []
    | some definition =>
      if used.contains origin then
        { path := [field, origin, 12, 0], role := .aliasDeclaration, name := some definition.name,
          result := .declares } ::
        (definition.columns.getD []).mapIdx fun index name =>
          { path := [field, origin, 12, 1, index], role := .aliasDeclaration, name := some name,
            result := .declares }
      else []

/-- Restore written query indexes in source restrictions. SQL errors retain their names. -/
def CommonTableCopies.originalIssue (copies : CommonTableCopies) (field : Nat) : SourceIssue → SourceIssue
  | .value (.restriction path kind) => .value (.restriction (copies.originalPath field path) kind)
  | .value (.prepare error) => .value (.prepare error)
  | .noSuchTable name => .noSuchTable name

/-- Inspect the names produced by a completed query copy, using the ordinary source
expander and any already completed explicit source column lists. -/
def commonTableOutput (catalog : Catalog) (field index : Nat) (initial : Option Catalog := none)
    (env : ReadEnvironment := {}) :
    CommonTableCopyM (Scope × List Syntax.ResultColumn × List String) := do
  let copies ← get
  liftM ((expandQuerySources catalog field copies.queries.toList copies.columnNames initial (copies.environment env)
    (copies.queries.size + 1) index).mapError (copies.originalIssue field))

/-- Check an explicit CTE column count after its body expands, and retain its names.
An absent column list keeps the query's ordinary derived-column names. -/
def nameCommonTableCopy (catalog : Catalog) (field index : Nat)
    (definition : Syntax.CommonTable) (initial : Option Catalog := none)
    (env : ReadEnvironment := {}) : CommonTableCopyM Unit := do
  let (_, _, names) ← commonTableOutput catalog field index initial env
  if let some columns := definition.columns then
    if names.length != columns.length then
      throw (.value (.prepare (.commonTable (.columns definition.name names.length columns.length))))
    modify fun state => { state with columnNames := (index, columns) :: state.columnNames }

/-- Refuse a prepared recursive definition after ordinary name and column-count checks.
A recursive aggregate is SQLite's preparation error. Otherwise no copied recursive source
can reach evaluation: its source-name placeholders exist only for these checks. -/
def CommonTableCopies.recursionIssue (copies : CommonTableCopies) (field : Nat)
    (queries : List Resolved.Query) : Option ValueIssue := do
  let (index, arms) ← copies.recursive.head?
  if arms.any (fun arm => (queries[arm]?).any (·.aggregate)) then
    return .prepare (.commonTable (.recursiveAggregate))
  return .restriction [field, index] .recursiveCommonTable

/-- Rewrite clause indexes using a parent query's copies. A reference outside that
parent's ordinary children is malformed syntax and remains a model restriction. -/
def reindexCommonTableQuery (field : Nat) (owner : Option Nat) (mapping : List (Nat × Nat))
    (query : Syntax.Subquery) : Except SourceIssue Syntax.Subquery :=
  ({ query with parent := none, commonTable := none }).reindexM fun index =>
    match mapping.lookup index with
    | some copied => pure copied
    | none => .error (.value (.restriction ([field] ++ owner.toList) .subqueryHere))

/-- Check written CTE names and parent indexes before copying a statement or stored
view. Unused bodies remain unresolved; duplicate names and malformed links do not. -/
def checkCommonTableSyntax (field : Nat) (written : List Syntax.Subquery) : Except SourceIssue Unit := do
  if let some error := duplicateCommonTable written then throw (.value (.prepare (.commonTable error)))
  for index in List.range written.length do
    if (written[index]?.bind (·.parent)).any (index ≤ ·) then
      throw (.value (.restriction [field, index] .subqueryHere))

/-- Whether a written source names a stored view that expansion must copy: it has no indexed query and
no function arguments, and its name is a view of the catalog, or, with the schema name {lit}`before`, a
view of the optional catalog {lit}`initial` of the initial database. -/
def Syntax.TableReference.namesStoredView (catalog : Catalog) (initial : Option Catalog)
    (source : Syntax.TableReference) (env : ReadEnvironment := {}) : Bool :=
  source.query.isNone && source.arguments.isNone &&
    (match env.catalogs with
      | none => match source.schema with
        | none => (catalog.findView source.table).isSome
        | some _ => source.readsInitial && (initial.bind (·.findView source.table)).isSome
      | some _ =>
        let owner := if source.readsInitial && initial.isSome then initial else (env.lookup catalog source).map Prod.snd
        (owner.bind (·.findView source.table)).isSome)

/-- Whether expansion must copy this statement: it has WITH definitions or a written
FROM/JOIN name without function arguments finds a stored view. Unrelated catalog
views and invalid function calls keep the ordinary source-resolution path. A source with the schema name
{lit}`before` looks for its view in the optional catalog {lit}`initial` of the initial database. -/
def querySourceCopiesNeeded (catalog : Catalog) (query : Syntax.Subquery)
    (written : List Syntax.Subquery) (initial : Option Catalog := none)
    (env : ReadEnvironment := {}) : Bool :=
  written.any (·.commonTable.isSome) || (query :: written).any fun query =>
    query.source.any fun first =>
      (first :: query.joins.map (·.source)).any (·.namesStoredView catalog initial env)

/-- A bound on a query-source nesting path: the statement's indexed syntax plus one
root, and each stored view's indexed syntax plus its root, also in the optional initial catalog. Active definition checks
reject repeated views and CTEs before any cycle can exhaust this finite bound. -/
def querySourceDepth (catalog : Catalog) (written : List Syntax.Subquery) (initial : Option Catalog := none)
    (env : ReadEnvironment := {}) : Nat :=
  let catalogs := (env.catalogs.map (·.slots.map Prod.snd)).getD [catalog]
  (initial.toList ++ catalogs).foldl (fun n entries => entries.foldl (fun total object => match object.entry with
    | .view view => total + view.subqueries.length + 1
    | .table _ | .index _ | .trigger _ => total) n) (written.length + 1)

end Belay.Sqlite.Model
