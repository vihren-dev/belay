import Belay.Sqlite.Programs.Claims.PermittedReadRule
import Belay.Sqlite.Schema.Dispatch.SelectCatalogExecution

set_option doc.verso true

/-! The rule of a calm SELECT over one table at a context whose connection is that of a database
with a given catalog ({name}`Belay.Sqlite.Database.HasCatalog`), over the meaning of the query
(ADR 0035, D9): the database is a variable, so the rule does not ask whether the model lists the
results of the query on it or gives a permitted result. It is {lit}`Sql.check_query_meaning` with
the premises that a fixed catalog proves; {lit}`sql_select` applies it when the rule of listed
results ({lit}`Sql.check_query_catalog_rows`) does not apply. -/

namespace Belay.Sqlite

open Belay.Sqlite.Model

/-- Readiness of a read over a catalog: for every connection {lit}`connection` that is the
connection of a database {lit}`db` with some counters, database {lit}`catalog` whose catalog
{lit}`db` has, SELECT statement, query {lit}`selected`, catalog position, catalog table
{lit}`shape` and values, if the statement resolves on the catalog of {lit}`catalog` to
{lit}`selected` without subqueries, {lit}`selected` reads only the table at the position, which is
{lit}`shape`, is calm, not compound, binds no {lit}`LIMIT` or {lit}`OFFSET` parameter, and the
overflow test of {lit}`selected` ({name}`Resolved.Query.overflowOutcome`) with the values over the
scanned rows of the table in {lit}`db` gives {lean}`some false`, then:

* the statement resolves on {lit}`connection` to {lit}`selected`, and the meaning covers it;
* the context of the query at the clock value 0 is the context of the values;
* the readiness check in that context gives {name}`Resolved.Readiness.noneFails`;
* the sources give source rows in that context, and these rows are the scanned rows.

Proof sketch: the catalog transfers the resolution ({name}`select_resolution_of_same_catalog`);
a calm statement reads no clock and no counter ({name}`Connection.queryContext_of_quiet`); the
table of the catalog gives the source rows ({name}`Resolved.Query.source_first`), and
{name}`Connection.SelectReady.of_calm` gives the readiness. -/
theorem Connection.readyRead_of_catalog {connection : Connection} {db : Database}
    {counters : Counters} (connected : connection = db.raw.connection counters)
    {catalog : Database} (schema : db.HasCatalog catalog) {statement : Syntax.Statement}
    (select : statement.asQuery?.isSome = true) {selected : Resolved.Query}
    {after : ResolveState}
    (resolved : resolveStatement runContext (catalog.raw.connection {}).resolveState statement =
      .ok (.query selected [], after))
    {position : Nat} {shape : CatalogTable} (sources : selected.sources = [.first position])
    (present : catalog.raw.catalog.tableAt position = some shape)
    (calm : (Resolved.Statement.query selected []).Calm) (single : selected.compound = none)
    (limitParameter : selected.limitParameter = none)
    (offsetParameter : selected.offsetParameter = none) {parameters : List Value}
    (noOverflow : selected.overflowOutcome (Resolved.EvalContext.bound parameters)
      (db.scanAt position) = some false) :
    ∃ here rows, resolveStatement runContext connection.resolveState statement =
        .ok (.query selected [], here) ∧ selected.coveredWith [] = true ∧
      connection.queryContextAt 0 parameters selected [] = Resolved.EvalContext.bound parameters ∧
      selected.readiness (connection.queryContextAt 0 parameters selected [])
        connection.state.database = .noneFails ∧
      selected.source (connection.queryContextAt 0 parameters selected [])
        connection.state.database = some rows ∧ rows.rows = db.scanAt position := by
  have database : connection.state.database = db.raw := by rw [connected]; rfl
  have catalogs : connection.state.database.catalog = catalog.raw.catalog := by
    rw [database]; exact schema
  have equal := select_resolution_of_same_catalog runContext statement select
    connection.resolveState (catalog.raw.connection {}).resolveState catalogs
  rw [resolved] at equal
  obtain ⟨here, resolvedHere⟩ : ∃ here, resolveStatement runContext
      connection.resolveState statement = .ok (.query selected [], here) := by
    cases found : resolveStatement runContext connection.resolveState statement with
    | error _ => simp [found, Except.map] at equal
    | ok pair =>
      simp only [found, Except.map, Except.ok.injEq] at equal
      exact ⟨pair.2, by rw [← equal]⟩
  obtain ⟨table, scan⟩ := Database.table_of_catalog schema present
  rw [scan] at noOverflow
  have context : connection.queryContextAt 0 parameters selected [] =
      Resolved.EvalContext.bound parameters :=
    Connection.queryContext_of_quiet connection parameters selected calm.quiet
  have found := Resolved.Query.source_first (Resolved.EvalContext.bound parameters) selected
    connection.state.database position _ sources (by rw [database]; exact table)
  have covered : selected.coveredWith [] = true := by
    simp [Resolved.Query.coveredWith, single, sources, Resolved.QuerySource.first]; rfl
  have ready := (Connection.SelectReady.of_calm connection parameters calm single
    limitParameter offsetParameter found (by simp) noOverflow (by simp [covered])).readiness
  exact ⟨here, _, resolvedHere, covered, context, ready, by rw [context]; exact found,
    scan.symm⟩

/-- Ready catalog rule: for every script of one SELECT statement with its values, context
{lit}`state`, database {lit}`db` with counters such that the connection of {lit}`state` is the
connection of {lit}`db` with the counters, database {lit}`catalog` whose catalog {lit}`db` has,
query {lit}`selected`, catalog position, catalog table {lit}`shape` and post, the program
{name}`query` of the script checks the post at {lit}`state` when:
* the statement resolves on the catalog of {lit}`catalog` to {lit}`selected` without subqueries;
* {lit}`selected` reads only the table at the position, which is {lit}`shape` in the catalog;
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
Proof sketch: {name}`Connection.readyRead_of_catalog` gives the resolution on the connection of
{lit}`state`, the readiness and the source rows, so {name}`Sql.check_query_meaning` applies. -/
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
        post (.ok list) (state.next chosen state.connection)) :
    (query script one).check post state := by
  obtain ⟨_, rows, resolvedHere, covered, context, ready, found, scanned⟩ :=
    Connection.readyRead_of_catalog connected schema (by rw [isSelect]; rfl) resolved sources
      present calm single limitParameter offsetParameter noOverflow
  refine Sql.check_query_meaning (value := 0) isStatement isSelect resolvedHere
    (by simp [statementClock, calm.readsClock]) (calm.firstUnknown _) covered ready found ?_
  rw [context, scanned]
  exact reached

end Belay.Sqlite
