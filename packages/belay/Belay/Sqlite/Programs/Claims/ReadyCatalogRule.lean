import Belay.Sqlite.Programs.Claims.PermittedReadRule
import Belay.Sqlite.Schema.Dispatch.SelectCatalogExecution

set_option doc.verso true

/-! The rule of a calm SELECT on a connection with a given catalog
({name}`Belay.Sqlite.ExecutionContext.HasCatalog`), over the meaning of the query
(ADR 0035, D9): the database is a variable, so the rule does not ask whether the model lists the
results of the query on it or gives a permitted result. It is {lit}`Sql.check_query_meaning` with
the premises that a fixed catalog proves; {lit}`sql_select` applies it when the rule of listed
results ({lit}`Sql.check_query_catalog_rows`) does not apply. -/

namespace Belay.Sqlite

open Belay.Sqlite.Model

/-- For every query that reads one table of a shared catalog, its source in any evaluation
context gives the scanned rows, the column count of the table and no fault.
Proof sketch: {name}`Database.table_of_catalog` identifies the table and its scan. Apply
{name}`Resolved.Query.source_first` to that table. -/
theorem Database.source_first_of_catalog {db catalog : Database} (schema : db.HasCatalog catalog)
    {position : Nat} {shape : CatalogTable} (present : catalog.raw.catalog.tableAt position =
      some shape) {selected : Resolved.Query} (sources : selected.sources = [.first position])
    (context : Resolved.EvalContext) :
    selected.source context db.raw =
      some { rows := db.scanAt position, width := shape.columns.length, fault := .none } := by
  obtain ⟨table, scan⟩ := Database.table_of_catalog schema present
  rw [scan]
  exact Resolved.Query.source_first context selected db.raw position _ sources table

/-- For every connection, catalog database, SELECT statement and list of parameter values,
suppose that the connection's database has the catalog of the catalog database. On that catalog,
the statement resolves to a calm query without subqueries. Suppose that the meaning covers it,
its window binds to a query, and its sources in the context of the values give rows whose fault
is not {name}`Resolved.Fault.may`. The bound query must have no overflow on these rows.
Then, for some resolution state after the statement:
* the statement resolves on the connection to the same query without subqueries and that state;
* at clock value 0 the query context is the context of the bound values;
* {name}`Connection.SelectReady` holds at clock value 0 for the given values, source rows and
  bound query.
Proof sketch: {name}`select_resolution_of_same_catalog` transfers resolution. Calm expressions
have no fault by {name}`Resolved.Statement.Calm.faultless_nil`. Apply
{name}`Connection.SelectReady.of_faultless` to the bound window and the given source. -/
theorem Connection.readyRead_of_catalog {connection : Connection}
    {catalog : Database} (schema : connection.state.database.catalog = catalog.raw.catalog)
    {statement : Syntax.Statement}
    (select : statement.asQuery?.isSome = true) {selected : Resolved.Query}
    {after : ResolveState}
    (resolved : resolveStatement runContext (catalog.raw.connection {}).resolveState statement =
      .ok (.query selected [], after))
    {parameters : List Value} {bound : Resolved.Query} {rows : Resolved.SourceRows}
    (calm : (Resolved.Statement.query selected []).Calm) (covered : selected.coveredWith [] = true)
    (window : selected.bindWindow parameters = some bound)
    (found : selected.source (Resolved.EvalContext.bound parameters) connection.state.database =
      some rows)
    (certain : rows.fault ≠ .may)
    (noOverflow : bound.overflowOutcome (Resolved.EvalContext.bound parameters) rows.rows =
      some false) :
    ∃ here, resolveStatement runContext connection.resolveState statement =
        .ok (.query selected [], here) ∧
      connection.queryContextAt 0 parameters selected [] = Resolved.EvalContext.bound parameters ∧
      connection.SelectReady 0 parameters selected [] rows bound := by
  have equal := select_resolution_of_same_catalog runContext statement select
    connection.resolveState (catalog.raw.connection {}).resolveState schema
  rw [resolved] at equal
  obtain ⟨here, resolvedHere⟩ : ∃ here, resolveStatement runContext
      connection.resolveState statement = .ok (.query selected [], here) := by
    cases found : resolveStatement runContext connection.resolveState statement with
    | error _ => simp [found, Except.map] at equal
    | ok pair =>
      simp only [found, Except.map, Except.ok.injEq] at equal
      exact ⟨pair.2, by rw [← equal]⟩
  have context := Connection.queryContext_of_quiet connection parameters selected calm.quiet
  have faultless := calm.faultless_nil connection parameters (rows := rows.rows)
  rw [context] at faultless
  have single : selected.compound = none := by
    simpa [Resolved.Query.coveredWith] using
      (Bool.and_eq_true_iff.mp covered).1
  exact ⟨here, resolvedHere, context, Connection.SelectReady.of_faultless connection parameters
    calm single window found certain faultless noOverflow (by simp [covered])⟩

/-- For every one-statement SELECT on a database with the given catalog, suppose that it resolves
to a calm, covered query without subqueries. Its window must bind, its sources must give rows
without a possible fault, and its bound query must have no overflow on those rows. For every ranked
result that the resolved query permits on the bag of those source rows in the context of the
bound values ({name}`Resolved.Query.meaningOn`), consider each list that arranges that result
and each output that shows its canonical form. Suppose that the post holds for the successful
list at the next state with that output and the original connection ({name}`ExecutionContext.next`).
Then the query checks the post at the given state.
Proof sketch: {name}`Connection.readyRead_of_catalog` supplies resolution and readiness.
Apply {name}`Sql.check_query_meaning` in the context of the bound values. -/
theorem Sql.check_query_ready_catalog_sources {script : Script} {one : script.statements.length = 1}
    {statement : Syntax.Statement} {parameters : List Value}
    {columns source joins filter groupBy orderBy limit offset subqueries having distinct compound}
    (isStatement : script.statements = [(statement, parameters)])
    (isSelect : statement = .select columns source joins filter groupBy orderBy limit offset
      subqueries having distinct compound)
    {state : ExecutionContext} {catalog : Database} (schema : state.HasCatalog catalog)
    {selected : Resolved.Query} {after : ResolveState}
    (resolved : resolveStatement runContext (catalog.raw.connection {}).resolveState statement =
      .ok (.query selected [], after))
    {bound : Resolved.Query} {rows : Resolved.SourceRows}
    (clean : selected.withoutExpressionSubqueries = true)
    (calm : (Resolved.Statement.query selected []).Calm) (covered : selected.coveredWith [] = true)
    (window : selected.bindWindow parameters = some bound)
    (found : selected.source (Resolved.EvalContext.bound parameters)
      state.connection.state.database = some rows)
    (certain : rows.fault ≠ .may)
    (noOverflow : bound.overflowOutcome (Resolved.EvalContext.bound parameters) rows.rows =
      some false)
    {post : Except Nat (List (List Value)) → ExecutionContext → Prop}
    (reached : ∀ meant, selected.meaningOn (Resolved.EvalContext.bound parameters)
        (Bags.Bag.ofList rows.rows) meant → ∀ list, meant.arrange list →
      ∀ chosen : Output, chosen.Shows meant.canon →
        post (.ok list) (state.next chosen state.connection)) :
    (query script one).check post state := by
  obtain ⟨_, resolvedHere, context, ready⟩ :=
    Connection.readyRead_of_catalog schema (by rw [isSelect]; rfl) resolved calm covered
      window found certain noOverflow
  apply Sql.check_query_meaning (value := 0) isStatement isSelect resolvedHere
    (by simp [statementClock, calm.readsClock]) ready.known clean covered ready.readiness ready.found
  rwa [context]

/-- Ready catalog rule: for every script of one SELECT statement with its values, context
{lit}`state`, database {lit}`db` with counters such that the connection of {lit}`state` is the
connection of {lit}`db` with the counters, database {lit}`catalog` whose catalog {lit}`db` has,
query {lit}`selected`, catalog position, catalog table {lit}`shape` and post, the program
{name}`query` of the script checks the post at {lit}`state` when:
* the statement resolves on the catalog of {lit}`catalog` to {lit}`selected` without subqueries;
* {lit}`selected` reads only the table at the position, which is {lit}`shape` in the catalog;
* the expressions of {lit}`selected` contain no subquery. Evaluation proves this by default;
* {lit}`selected` is calm ({name}`Resolved.Statement.Calm`), no compound, and binds no
  {lit}`LIMIT` or {lit}`OFFSET` parameter;
* over the scanned rows of the table in {lit}`db` ({name}`Database.scanAt`), with the values of
  the statement, no aggregate overflows in any arrangement ({lit}`Query.overflowOutcome`);
* for each ranked result that the meaning of the query block on the bag of these rows permits
  ({name}`Resolved.Query.meaningOn`) in the context of the values
  ({name}`Resolved.EvalContext.bound`), each list of rows that it permits
  ({name}`Bags.Ranked.arrange`) and each output that shows its canonical form
  ({name}`Output.Shows`), the post holds for the list at the context after the step with that
  output and the connection of {lit}`state`.

The rule holds whether the model lists the results on {lit}`db` or gives a permitted result.
Proof sketch: {name}`Database.source_first_of_catalog` gives the scanned rows. Apply
{name}`Sql.check_query_ready_catalog_sources` with the literal window. -/
theorem Sql.check_query_ready_catalog {script : Script} {one : script.statements.length = 1}
    {statement : Syntax.Statement} {parameters : List Value}
    {columns source joins filter groupBy orderBy limit offset subqueries having distinct compound}
    (isStatement : script.statements = [(statement, parameters)])
    (isSelect : statement = .select columns source joins filter groupBy orderBy limit offset
      subqueries having distinct compound)
    {state : ExecutionContext} {db : Database} {counters : Counters}
    (connected : state.connection = db.raw.connection counters) {catalog : Database}
    (schema : db.HasCatalog catalog) {selected : Resolved.Query} {after : ResolveState}
    (resolved : resolveStatement runContext (catalog.raw.connection {}).resolveState statement =
      .ok (.query selected [], after))
    {position : Nat} {shape : CatalogTable} (sources : selected.sources = [.first position])
    (present : catalog.raw.catalog.tableAt position = some shape)
    (calm : (Resolved.Statement.query selected []).Calm) (single : selected.compound = none)
    (limitParameter : selected.limitParameter = none)
    (offsetParameter : selected.offsetParameter = none)
    (noOverflow : selected.overflowOutcome (Resolved.EvalContext.bound parameters)
      (db.scanAt position) = some false)
    {post : Except Nat (List (List Value)) → ExecutionContext → Prop}
    (reached : ∀ meant, selected.meaningOn (Resolved.EvalContext.bound parameters)
        (Bags.Bag.ofList (db.scanAt position)) meant → ∀ list, meant.arrange list →
      ∀ chosen : Output, chosen.Shows meant.canon →
        post (.ok list) (state.next chosen state.connection))
    (clean : selected.withoutExpressionSubqueries = true := by rfl) :
    (query script one).check post state := by
  have found := Database.source_first_of_catalog schema present sources
    (Resolved.EvalContext.bound parameters)
  exact Sql.check_query_ready_catalog_sources isStatement isSelect
    (catalog := catalog) (by change state.connection.state.database.catalog = _; rwa [connected])
    resolved clean calm
    (by simp [Resolved.Query.coveredWith, single, sources, Resolved.QuerySource.first]; rfl)
    (Resolved.Query.bindWindow_literal parameters selected limitParameter offsetParameter)
    (by rw [connected]; exact found) (by simp) noOverflow reached

end Belay.Sqlite
