module

public import Belay.Sqlite.Model.Resolution.Select.DerivedColumns
public import Belay.Sqlite.Model.Resolution.Scope.ReadEnvironment
public import Belay.Sqlite.Model.Catalog.Exec -- shake: keep
public import Belay.Sqlite.Model.Forms.Exec -- shake: keep
public import Belay.Sqlite.Model.Resolution.Scope.Bindings
public import Belay.Sqlite.Model.Resolution.Scope.Context
public import Belay.Sqlite.Model.Resolution.Scope.Errors
public import Belay.Sqlite.Model.Resolution.Scope.Restrictions
public import Belay.Sqlite.Model.Resolution.Scope.Traced
public import Belay.Sqlite.Model.Resolution.Write.TriggerProgram
public import Belay.Sqlite.Model.Values.Exec -- shake: keep
import Belay.Sqlite.Model.Resolution.Ddl.DefinitionResolution
import Belay.Sqlite.Model.Resolution.Scope.NameTrace -- shake: keep (Verso reference to NameTrace.settled)
import Belay.Sqlite.Model.Resolution.Select.CommonTables
import Belay.Sqlite.Model.Resolution.Select.MaterializedColumns
import Belay.Sqlite.Model.Resolution.Select.CompoundQueries
import Belay.Sqlite.Model.Resolution.Select.QueryBody
import Belay.Sqlite.Model.Resolution.Select.ResultColumns
import Belay.Sqlite.Model.Resolution.Select.SourceExpansion
import Belay.Sqlite.Model.Resolution.Select.Sources
import Belay.Sqlite.Model.Resolution.Select.Subqueries
import Belay.Sqlite.Model.Resolution.Write.Assignments -- shake: keep (Verso reference to resolveViewModify)

public section

set_option doc.verso true

/-! Resolution of a {lit}`SELECT` statement with its subqueries (ADR 0018, D1): the sources of
its query, its subqueries ({lit}`SubqueryResolution`), whose syntax is at child 8 of
{lit}`Syntax.Statement.select`, and then the body of its query, or of its compound from the
terms among its subqueries (ADR 0019, D3). -/

namespace Belay.Sqlite.Model

/-- Project table names from one catalog. An unqualified {lit}`sqlite_schema`
or {lit}`sqlite_master` reads MAIN, even when TEMP has tables. The TEMP-only
aliases select TEMP. The model has no root page numbers or original SQL. -/
def catalogNames? (catalog : Catalog) (query : Syntax.Subquery)
    (subqueries : List Syntax.Subquery) (env : ReadEnvironment := {}) :
    Option (Resolved.Query × ScopeSource) := do
  let some source := query.source | none
  let tempOnly := tempCatalogName source.table
  guard (tempOnly || source.table.sameName (name! "sqlite_master") || source.table.sameName (name! "sqlite_schema"))
  guard (source.query.isNone && source.arguments.isNone &&
    query.joins.isEmpty && query.groupBy.isEmpty && query.orderBy.isEmpty && query.limit.isNone &&
    query.offset.isNone && subqueries.isEmpty && query.having.isNone && !query.distinct &&
    query.compound.isNone && query.commonTable.isNone)
  let [.expression (.identifier field _) alias _] := query.columns | none
  let some (.compare .eq (.identifier kind _) (.string value)) := query.filter | none
  guard (field.sameName (name! "name") && kind.sameName (name! "type") && value == bytes! "table")
  let slot ← match source.schema with
    | some name => env.catalogs.bind (·.named name)
    | none => some (if tempOnly then .temp else .main)
  guard (!tempOnly || slot == .temp)
  let owner ← match env.catalogs with
    | some catalogs => catalogs.get slot
    | none => if slot == .main then some catalog else none
  let scope : ScopeSource :=
    { name := source.alias.getD source.table, aliased := source.alias.isSome,
      schema := slot, schemaName := env.name slot,
      columns := [{ name := name! "name", declaredType := some "TEXT" }] }
  let rows := owner.filterMap fun object => match object.entry with
    | .table _ => some [Value.text object.name.bytes]
    | .view _ | .index _ | .trigger _ => none
  return ({ sources := [{ kind := .inner, source := .pragma (.fixed 1 rows), condition := none }],
            filter := none, aggregate := false, groupBy := [], columns := [.scalar (.column 0)],
            names := [alias.map (·.text) |>.getD "name"], orderBy := [], offset := 0, limit := none }, scope)

/-- Resolve an implicit rowid read in one current table. Reuse an INTEGER
PRIMARY KEY when present. Otherwise the scan appends one hidden INTEGER
cell that all three spellings can name. Keep the table's catalog position
in the trace and the translated scan operand in the executable query.
A failed attempt outside this shape keeps the original restriction. -/
private def rowidSelect? {α : Type}
    (project : Resolved.Query → List Resolved.Query → Scope → (Unit → List DerivedColumn) → α)
    (dqs : Bool) (catalog : Catalog) (query : Syntax.Subquery)
    (subqueries : List Syntax.Subquery) (env : ReadEnvironment) :
    Option (Traced SourceIssue α) := do
  let some reference := query.source | none
  guard (query.joins.isEmpty && subqueries.isEmpty && query.compound.isNone &&
    query.commonTable.isNone && reference.query.isNone && reference.arguments.isNone &&
    !reference.readsInitial)
  let binding := resolveReferenceTraced catalog [1] reference (env := env)
  let .ok (.table operand, source) := binding.drop | none
  guard source.hasRowid
  let (_, owner) ← env.lookup catalog reference
  let table ← owner.tableAt (← source.catalogPosition)
  let scan : Resolved.Source := if table.rowidAlias.isSome then .table operand else .rowidTable operand
  let visible : ScopeSource := match table.rowidAlias with
    | some index => { source with rowidIndex := some index }
    | none =>
      let index := source.columns.length
      { source with
        rowidIndex := some index
        hidden := [index]
        columns := source.columns ++ [{ name := name! "rowid", declaredType := some "INTEGER" }] }
  let scope := [visible]
  let pending : PendingSource := { item := .table operand, kind := .inner, condition := .none }
  return do
    Traced.recordAll binding.trace
    let (body, _) ← (resolveQueryBodyTraced dqs scope { later := [] } [] [pending] query).mapError .value
    let resolved := { body with sources := [{ kind := .inner, source := scan, condition := none }] }
    pure (project resolved [] scope fun _ =>
      resultSourceColumns scope { later := [] } query.columns
        (materializedNames scope { later := [] } query.columns resolved.names))

/-- Resolve a {lit}`SELECT` with its subqueries and retain the refreshed source scope:
its columns supply the same metadata to query execution and catalog observation.
A direct rowid read over one table can add one hidden cell to the scan.
For an ordinary statement use {lit}`resolveSelect`. The result contains the statement's
query and its subqueries, or SQLite's {lit}`no such table: %s`, a prepare error or a
restriction. Used WITH and stored-view definitions are copied before ordinary
resolution; unused definitions do not enter the executable query list. Stored views
resolve against the current catalog and hide ordinary caller names. SQLite expands the {lit}`*` of the statement's query ({name}`starIssue`) before
its subqueries. A compound query resolves from its terms ({name}`resolveCompoundBodyTraced`). A query
without {lit}`FROM`, or a term of the compound without {lit}`FROM`, that has a call that can
fail, in a statement with a subquery that is no term, is
{name}`RestrictionKind.subqueryFallibleCall`. The optional {lit}`initial` is the catalog of the initial database
of a two-state query: a source {lit}`before.t` resolves there ({name}`resolveReferenceTraced`); without it such a
source is {name}`RestrictionKind.initialDatabase`. The occurrences are those of the sources, the
subqueries and the clauses of the query; a name of a copy of a {lit}`WITH` definition or a stored view is
moved to the written statement ({name}`CommonTableCopies.originalOccurrence`), and each name is
recorded once ({name}`NameTrace.settled`). -/
def resolveSelectProjectTraced {α : Type}
    (project : Resolved.Query → List Resolved.Query → Scope → (Unit → List DerivedColumn) → α)
    (context : ResolveContext) (catalog : Catalog) (query : Syntax.Subquery)
    (subqueries : List Syntax.Subquery) (initial : Option Catalog := none)
    (env : ReadEnvironment := {}) :
    Traced SourceIssue α :=
  let dqs := context.profile.dqsDml
  let ordinary : Traced SourceIssue α := do
    let expanded ← prepareQuerySourcesTraced catalog 8 query subqueries initial env
    let env := expanded.copies.environment env
    let query := expanded.query
    let subqueries := expanded.copies.queries.toList
    let columnNames := expanded.copies.columnNames
    let viewRoots := expanded.copies.viewRoots
    let result : Traced SourceIssue α := do
      let (pending, scope) ← resolveSourcesTraced catalog query.source query.joins 0
        (fun index => sourceExpansion catalog 8 subqueries none index columnNames initial env) [] initial env
      if let some issue := starIssue scope query.columns then throw (.value issue)
      let main : QueryScope := { scope, pending, outer := 0, outerAliases := [],
                                 aliases := (resultAliases scope query.columns).filterMap id }
      let scopes ← subqueryScopesTraced catalog 8 main query.compound subqueries columnNames viewRoots initial env
      let (resolvedSubqueries, shapes) ← (resolveSubqueryBodiesTraced dqs catalog 8 main query.compound scopes subqueries columnNames viewRoots initial env).mapError .value
      let main ← (main.refreshTraced catalog shapes query initial env).mapError .value
      let scope := main.scope
      let pending := main.pending
      let scopes := scopes.map fun scope => { scope with scope := scope.scope.refreshSources shapes }
      let body : Traced ValueIssue (Resolved.Query × List Resolved.Query × (Unit → List DerivedColumn)) := match query.compound with
        | some compound => do
          let terms ← compoundTerms 0 none compound (scopes.map QueryScope.scope) subqueries resolvedSubqueries shapes
          pure ((← resolveCompoundBodyTraced dqs 0 query compound terms).1, terms.map CompoundTerm.query,
            fun _ => compoundSourceColumns (terms.map fun term =>
              resultSourceColumns term.scope term.shapes term.written.columns
                (materializedNames term.scope term.shapes term.written.columns term.query.names)))
        | none => do
          let (resolved, _) ← resolveQueryBodyTraced dqs scope { later := shapes } [] pending query
          pure (resolved, [resolved], fun _ =>
            resultSourceColumns scope { later := shapes } query.columns
              (materializedNames scope { later := shapes } query.columns resolved.names))
      let (resolvedQuery, ran, columns) ← body.mapError SourceIssue.value
      if let some issue := expanded.copies.recursionIssue 8 resolvedSubqueries then throw (.value issue)
      let terms := (query.compound.map Syntax.Compound.terms).getD []
      if (List.range subqueries.length).any (!terms.contains ·) &&
          ran.any fun (ran : Resolved.Query) => ran.sources.isEmpty && ran.expressions.any (·.any Resolved.Expr.isFallibleCall) then
        throw (SourceIssue.value (ValueIssue.restriction [] .subqueryFallibleCall))
      pure (project resolvedQuery resolvedSubqueries scope columns)
    (result.settle.mapError (expanded.copies.originalIssue 8)).mapOccurrences (expanded.copies.originalOccurrence 8)

  match ordinary.drop with
  | .error (.value (.restriction _ .rowidName))
  | .error (.value (.restriction _ .aliasInExpression)) =>
    -- In WHERE, even a result alias named rowid loses to the table's rowid.
    (rowidSelect? project dqs catalog query subqueries env).getD ordinary
  | .error (.value (.restriction _ .systemTable)) =>
    match catalogNames? catalog query subqueries env, query.source with
    | some (resolved, source), some written =>
      let trace := written.schemaOccurrences [1] ++
        [tableOccurrence [1] written.table (.source (source.reference 0))] ++
        written.alias.toList.map (aliasOccurrence [1])
      ⟨.ok (project resolved [] [source] fun _ =>
        resultSourceColumns [source] { later := [] } query.columns
          (materializedNames [source] { later := [] } query.columns resolved.names)), trace⟩
    | _, _ => ordinary
  | _ => ordinary

/-- Resolve an ordinary SELECT without computing the schema of a materialized copy. -/
def resolveSelectDetailsTraced (context : ResolveContext) (catalog : Catalog) (query : Syntax.Subquery)
    (subqueries : List Syntax.Subquery) (initial : Option Catalog := none)
    (env : ReadEnvironment := {}) :
    Traced SourceIssue (Resolved.Query × List Resolved.Query × Scope) :=
  resolveSelectProjectTraced (fun q qs scope _ => (q, qs, scope)) context catalog query subqueries initial env

/-- The query, the subqueries and the scope of a {lit}`SELECT`:
{name}`resolveSelectDetailsTraced` without its trace. -/
def resolveSelectDetails (context : ResolveContext) (catalog : Catalog) (query : Syntax.Subquery)
    (subqueries : List Syntax.Subquery) (initial : Option Catalog := none)
    (env : ReadEnvironment := {}) :
    Except SourceIssue (Resolved.Query × List Resolved.Query × Scope) :=
  (resolveSelectDetailsTraced context catalog query subqueries initial env).drop

/-- Resolve a SELECT to its query statement or prepare error, with the input catalog unchanged.
Model restrictions retain their original syntax paths. This uses the same query and source
metadata resolution as {name}`resolveSelectDetailsTraced`; the statement needs only its executable
queries. The trace holds the names that were decided, also when the resolution fails. -/
def resolveSelectTraced (context : ResolveContext) (catalog : Catalog) (query : Syntax.Subquery)
    (subqueries : List Syntax.Subquery) (initial : Option Catalog := none)
    (env : ReadEnvironment := {}) :
    Traced NodeRestriction (Resolved.Statement × Catalog) :=
  let details := resolveSelectDetailsTraced context catalog query subqueries initial env
  ⟨match details.drop with
    | .ok (resolvedQuery, resolvedSubqueries, _) => .ok (.query resolvedQuery resolvedSubqueries, catalog)
    | .error (.noSuchTable name) => prepareError catalog (.noSuchTable name)
    | .error (.value issue) => issueResolution catalog [] issue, details.trace⟩

/-- The statement of a SELECT: {name}`resolveSelectTraced` without its trace. -/
def resolveSelect (context : ResolveContext) (catalog : Catalog) (query : Syntax.Subquery)
    (subqueries : List Syntax.Subquery) (initial : Option Catalog := none)
    (env : ReadEnvironment := {}) : StatementResolution :=
  (resolveSelectTraced context catalog query subqueries initial env).drop

/-! The columns of a view, as SQLite reads them when a statement needs them (ADR 0017): the
resolver of {lit}`SELECT * FROM view` gives them, and the errors of the view's query that
SQLite finds at that point ({lit}`ExprError.viewReadClass`) are the errors of the
statement. A statement that reads the view's columns is {lit}`PRAGMA table_info` of the view
and a write to it. -/

/-- The query {lit}`SELECT * FROM view` that supplies the columns of a view. -/
def viewColumnsQuery (view : Identifier) : Syntax.Subquery :=
  { columns := [.star], source := some { table := view, alias := none }, joins := [], filter := none,
    groupBy := [], orderBy := [], limit := none, offset := none, parent := none }

/-- The columns of a view whose explicit name list has another width than its query. SQLite
keeps the names of the list, with its duplicate-name suffixes, and no declared types, because it
copies the types only when the widths agree. The columns are those of the name list over a body of
literals with the same width, resolved by the ordinary select resolver; none when that fails. -/
def widthMismatchColumns (context : ResolveContext) (view : Identifier) (names : List Identifier) :
    Option (List CatalogColumn) :=
  let literals : Syntax.Subquery :=
    { columns := names.map fun _ => .expression .null none "NULL", source := none, joins := [],
      filter := none, groupBy := [], orderBy := [], limit := none, offset := none, parent := none }
  match resolveSelectDetails context (Catalog.createView [] view { columns := some names, query := literals })
      (viewColumnsQuery view) [] with
  | .ok (_, _, [source]) => some source.columns
  | .ok (_, _, []) | .ok (_, _, _ :: _ :: _) | .error _ => none

/-- The issue for a view body that the model cannot place before the statement runs. -/
def viewBodyCheck : SourceIssue := .value (.restriction [] .viewBodyCheck)

/-- The result of reading the columns of a view when the view's query fails with a prepare
error ({name}`ExprError.viewReadClass`). The width check of the view's own explicit name list
is not part of the read: the columns are those of {name}`widthMismatchColumns`. The same
check of another view, which SQLite also skips, is the restriction
{name}`RestrictionKind.viewBodyCheck`, because the model has no columns for it. So is an error that
SQLite finds only when a statement runs the view. Any other error stays the error. -/
def viewPrepareFailure (context : ResolveContext) (catalog : Catalog) (view : Identifier) (error : ExprError) :
    Except SourceIssue (List CatalogColumn) :=
  match error.viewReadClass with
  | .found | .column => .error (.value (.prepare error))
  | .later => .error viewBodyCheck
  | .width name =>
    match (catalog.findView view).bind (·.2.columns) with
    | some names =>
      if name.sameName view then
        match widthMismatchColumns context view names with
        | some columns => .ok columns
        | none => .error viewBodyCheck
      else .error viewBodyCheck
    | none => .error viewBodyCheck

/-- The columns of a view as SQLite reads them: the columns of {lit}`SELECT * FROM view`
({name}`viewColumnsQuery`) resolved by the select resolver, or the issue that the read fails
with. A missing table is its issue. A model restriction of the query stays that restriction. -/
def viewColumns (context : ResolveContext) (catalog : Catalog) (view : Identifier)
    (env : ReadEnvironment := {}) : Except SourceIssue (List CatalogColumn) :=
  let query := viewColumnsQuery view
  let source := query.source.map fun ref => { ref with schema := env.focus.map env.name }
  match resolveSelectDetails context catalog { query with source } [] none env with
  | .ok (_, _, [source]) => .ok source.columns
  | .ok (_, _, []) | .ok (_, _, _ :: _ :: _) => .error viewBodyCheck
  | .error (.noSuchTable name) => .error (.noSuchTable name)
  | .error (.value (.restriction path kind)) => .error (.value (.restriction path kind))
  | .error (.value (.prepare error)) => viewPrepareFailure context catalog view error

/-- The statement resolution of an issue of reading a view: a missing table or a prepare error
keeps the catalog, and a restriction refuses the script. -/
def readIssueResolution (catalog : Catalog) : SourceIssue → StatementResolution
  | .noSuchTable name => prepareError catalog (.noSuchTable name)
  | .value issue => issueResolution catalog [] issue

/-- The name of the view in a write that SQLite refuses with {name}`PrepareError.viewModify`, and
none for every other prepare error. -/
def PrepareError.viewModified? : PrepareError → Option Identifier
  | .viewModify name => some name
  | .unknownDatabase _ | .temporaryQualified | .temporaryTriggerQualified | .foreignSchema ..
  | .viewVariables | .tableExists _ | .viewExists _ | .indexNameUsed _ | .tableNameUsed _
  | .indexExists _ | .noSuchTable _ | .noSuchView _ | .useDropTable _ | .useDropView _
  | .noSuchIndex _ | .tableMayNotBeDropped _ | .noSuchReferencedTable _ | .foreignKeyMismatch ..
  | .noSuchTrigger _ | .triggerExists _ | .viewNotIndexed | .viewAddColumn | .viewTrigger .. | .renameTargetTaken _
  | .viewNotAltered _ | .viewColumnsNotRenamed _ | .renameNoSuchColumn _ | .dependentObject .. | .dropColumn _
  | .expression _ => none

/-- Whether a resolved statement is the refusal of a write to a view
({name}`PrepareError.viewModified?`). -/
def Resolved.Statement.isViewModify : Resolved.Statement → Bool
  | .prepareError error => error.viewModified?.isSome
  | .createView .. | .createTableAs .. | .createTable .. | .createIndex .. | .createTrigger .. | .addColumn .. | .rewrite _ | .dropColumn ..
  | .drop .. | .begin | .commit | .rollback | .setting .. | .query .. | .insert .. | .update ..
  | .upsert .. | .insertSelect .. | .delete .. => false

/-- Complete the resolution of a write to a view ({name}`resolveViewModify`): SQLite reads the
columns of the view first, so a view that it cannot read gives that error instead; any other
error of the write, such as the rows of an INSERT with different widths, which the parser finds
first, stays. -/
def resolveViewTarget (context : ResolveContext) (catalog : Catalog) (view : Identifier)
    (written : StatementResolution) : StatementResolution :=
  match written with
  | .error restriction => .error restriction
  | .ok (statement, after) =>
    if statement.isViewModify then
      match viewColumns context catalog view with
      | .ok _ => .ok (statement, after)
      | .error issue => readIssueResolution catalog issue
    else .ok (statement, after)

/-! Query preparation can resolve source names against the initial database. -/

/-- Whether the query or one of its subqueries, which hold every derived table, expression subquery, common
table and compound term of the statement, has a source with a schema name. Only such a query needs the
initial database. A schema name in a column, as in {lit}`before.t.a`, needs a source with that schema name,
so it does not change the result. -/
def usesSchema (query : Syntax.Subquery) (subqueries : List Syntax.Subquery) : Bool :=
  (query :: subqueries).any Syntax.Subquery.hasSchemaSource

/-- Resolve a query against the catalog of the initial database and the catalog of the current database.
A query with no source that has a schema name resolves as {name}`resolveSelect` does without an initial
catalog, so that the initial catalog cannot change it ({lit}`resolveTwoState_ordinary`); a query with such a
source resolves its sources of {lit}`before` in the initial catalog and all others in the current catalog.
The current database supplies MAIN with an empty TEMP. -/
def resolveTwoState (context : ResolveContext) (initial current : Catalog) (query : Syntax.Subquery)
    (subqueries : List Syntax.Subquery) : StatementResolution :=
  if usesSchema query subqueries then
    resolveSelect context current query subqueries (some initial) (ReadEnvironment.forWrite (Schemas.pair current []) .main)
  else resolveSelect context current query subqueries

/-! A statement can depend on the initial database through a query or a subquery. -/

/-- Whether a resolved statement reads the initial database: it is a query, or has a subquery, with a
source in it ({name}`Resolved.Query.readsInitial`). A statement that is not a query reads no
initial database, because the resolver gives sources of the initial origin only to queries. -/
def Resolved.Statement.readsInitial : Resolved.Statement → Bool
  | .query main inner => main.readsInitial || inner.any Resolved.Query.readsInitial
  | .createView .. | .createTableAs .. | .createTable .. | .createIndex .. | .createTrigger .. | .addColumn ..
  | .rewrite _ | .dropColumn .. | .drop ..
  | .begin | .commit | .rollback | .insert .. | .update .. | .upsert .. | .insertSelect .. | .delete .. | .prepareError _
  | .setting .. => false

end Belay.Sqlite.Model
