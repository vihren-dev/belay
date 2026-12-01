import Belay.Sqlite.Tooling.Counterexamples.SelectCatalogExecution
import Belay.Sqlite.Tooling.Counterexamples.SelectContextExecution

set_option doc.verso true

/-! The rules of a calm SELECT over one table in a check ({lit}`Sql.check`): at any context whose
connection has a fixed catalog, for example the context that a write reached, and
at a context whose connection is that of a database with the catalog
({name}`Belay.Sqlite.Database.HasCatalog`). The second is the rule of
{lit}`Run.query_returns_catalog_rows` for a check: {lit}`sql_run` gives the check of a SELECT in a
program to the procedure of {lit}`sql_select`, which starts with these rules. -/

namespace Belay.Sqlite

open Belay.Sqlite.Model

/-- Context catalog check rule: for every script of one SELECT ({name}`Script.isSelect`) with its values,
proof that it has one statement, context {lit}`state`, database {lit}`catalog` such that the connection of
{lit}`state` has the same catalog as {lit}`catalog`, query, catalog position, catalog table {lit}`shape`
and post {lit}`P`, the program {name}`query` of the script checks {lit}`P` at {lit}`state` when:
* the output computed with {name}`statementOutputAt` on the fixed catalog equals the output of the
  query with no subqueries, both evaluated on the runtime connection;
* the query reads only the table at the position, which is {lit}`shape` in the catalog;
* the query is calm ({name}`Resolved.Statement.Calm`), no compound, and binds no {lit}`LIMIT` or
  {lit}`OFFSET` parameter;
* over the source rows of the table in the database of {lit}`state`, with the values of the statement,
  the query has no overflow in any arrangement ({lit}`Query.overflowOutcome`), a certain
  {lit}`DISTINCT`, and gives no permitted result ({lit}`Query.permittedOn`);
* for every result that the model permits for the query over these rows and every list of rows
  that the result permits ({name}`Bags.Ranked.arrange`), {lit}`P` holds for the list and every
  context whose connection is the connection of {lit}`state`.

The program gives one of these lists: the rows of the result in the order of its sample
({name}`sampleRows`). So the rule asks for {lit}`P` on more lists than the program gives, and it
cannot prove a post that holds only for the order of the sample; use
{name}`Sql.check_query_of_step_rows` for such a post.

The state can be any context, for example the context that a write reached; the clock, the statement
index, the counters and the outputs of {lit}`state` do not matter. Proof sketch: {name}`select_resolution_of_same_catalog` transfers the output equation to {lit}`state`, whose
database has the catalog of {lit}`catalog` and so the table; calm expressions have no fault
({name}`Resolved.Statement.Calm.faultless_nil`), and {name}`Sql.check_query_of_step_rows` gives the
check for the lists that some permitted result permits, which include the rows of the sample of each
result ({name}`arrange_sampleRows`). -/
theorem Sql.check_query_catalog_rows_at {script : Script} {one : script.statements.length = 1}
    {statement : Syntax.Statement} {parameters : List Value} (select : script.isSelect = true)
    (head : script.statements = [(statement, parameters)]) {state : ExecutionContext} {catalog : Database}
    (schema : state.HasCatalog catalog)
    {query : Resolved.Query} {position : Nat} {shape : CatalogTable}
    (observed : statementOutputAt runContext (catalog.raw.connection {}).resolveState statement
      state.clock state.index state.connection parameters =
      resolvedStepOutput state.clock state.index state.connection parameters (.query query []))
    (sources : query.sources = [.first position])
    (present : catalog.raw.catalog.tableAt position = some shape)
    (calm : (Resolved.Statement.query query []).Calm) (single : query.compound = none)
    (limitParameter : query.limitParameter = none) (offsetParameter : query.offsetParameter = none)
    (noOverflow : query.overflowOutcome (Resolved.EvalContext.bound parameters)
      (Resolved.sourceRows { shape, rows := state.connection.state.database.rows.getD position [] })
        =
        some false)
    (distinct : query.distinctRecordsCertain (Resolved.EvalContext.bound parameters)
      (Resolved.sourceRows { shape, rows := state.connection.state.database.rows.getD position [] }) = true)
    (listed : query.permittedOn 0
      (state.connection.state.counters.view (Resolved.Statement.query query []).counterReads)
      parameters state.connection.state.database [] = none)
    {post : Except Nat (List (List Value)) → ExecutionContext → Prop}
    (each : ∀ result ∈ query.possibleResults (Resolved.EvalContext.bound parameters)
        (Resolved.sourceRows { shape, rows := state.connection.state.database.rows.getD position [] }),
      ∀ rows, result.arrange rows → ∀ final : ExecutionContext, final.connection = state.connection →
        post (.ok rows) final) :
    (Belay.Sqlite.query script one).check post state := by
  have catalogs : state.connection.state.database.catalog = catalog.raw.catalog :=
    schema
  have table : state.connection.state.database.table position =
      some { shape, rows := state.connection.state.database.rows.getD position [] } := by
    simp [Model.Database.table, catalogs, present]
  refine Sql.check_query_of_step_rows select head state
    (property := fun rows => ∃ result ∈ query.possibleResults (Resolved.EvalContext.bound parameters)
      (Resolved.sourceRows { shape, rows := state.connection.state.database.rows.getD position [] }),
      result.arrange rows) ?_ fun rows ⟨result, member, arranged⟩ => each result member rows arranged
  have sel : statement.asQuery?.isSome = true := by simpa [Script.isSelect, head] using select
  have equal := select_resolution_of_same_catalog runContext statement sel
    state.connection.resolveState (catalog.raw.connection {}).resolveState catalogs
  have out : (runScriptStep runContext state.clock state.index state.connection statement parameters).output =
      statementOutputAt runContext (catalog.raw.connection {}).resolveState statement
        state.clock state.index state.connection parameters := by
    rw [runScriptStep_output, statementOutputAt]
    cases h : resolveStatement runContext state.connection.resolveState statement <;>
      cases k : resolveStatement runContext (catalog.raw.connection {}).resolveState statement <;>
      simp [h, k, Except.map] at equal ⊢ <;> simp [equal]
  rw [out, observed]
  exact (resolvedStepOutput_calm_scan _ _ _ _ sources table calm single limitParameter offsetParameter
    noOverflow distinct listed _).2 fun result member => ⟨result, member, arrange_sampleRows result⟩

/-- Catalog check rule: for every script of one SELECT ({name}`Script.isSelect`) with its values, proof
that it has one statement, context {lit}`state`, database {lit}`db` with counters such that the
connection of {lit}`state` is the connection of {lit}`db` with the counters, database {lit}`catalog`
whose catalog {lit}`db` has, query, catalog position, catalog table {lit}`shape` and post {lit}`P`, the
program {name}`query` of the script checks {lit}`P` at {lit}`state` when:
* the output computed with {name}`statementOutputAt` on the fixed catalog equals the output of the
  query with no subqueries, both evaluated on the runtime connection;
* the query reads only the table at the position, which is {lit}`shape` in the catalog;
* the query is calm ({name}`Resolved.Statement.Calm`), no compound, and binds no {lit}`LIMIT` or
  {lit}`OFFSET` parameter;
* over the scanned rows of the table in {lit}`db` ({name}`Database.scanAt`), with the values of the
  statement, the query has no overflow in any arrangement ({lit}`Query.overflowOutcome`), a certain
  {lit}`DISTINCT`, and gives no permitted result ({lit}`Query.permittedOn`);
* for every result that the model permits for the query over these rows and every list of rows
  that the result permits ({name}`Bags.Ranked.arrange`), {lit}`P` holds for the list and every
  context whose connection is the connection of {lit}`state`.

The program gives one of these lists: the rows of the result in the order of its sample
({name}`sampleRows`). So the rule asks for {lit}`P` on more lists than the program gives, and it
cannot prove a post that holds only for the order of the sample; use
{name}`Sql.check_query_of_step_rows` for such a post.

The clock, the statement index and the outputs of {lit}`state` do not matter. Proof sketch: the
catalog premise transfers directly to the connection of {lit}`db`, and its scan is the source rows of the table
({name}`Database.table_of_catalog`), so {name}`Sql.check_query_catalog_rows_at` applies. -/
theorem Sql.check_query_catalog_rows {script : Script} {one : script.statements.length = 1}
    {statement : Syntax.Statement} {parameters : List Value} (select : script.isSelect = true)
    (head : script.statements = [(statement, parameters)]) {state : ExecutionContext} {db : Database}
    {counters : Counters} (connected : state.connection = db.raw.connection counters) {catalog : Database}
    (schema : db.HasCatalog catalog) {query : Resolved.Query} {position : Nat} {shape : CatalogTable}
    (observed : statementOutputAt runContext (catalog.raw.connection {}).resolveState statement
      state.clock state.index state.connection parameters =
      resolvedStepOutput state.clock state.index state.connection parameters (.query query []))
    (sources : query.sources = [.first position])
    (present : catalog.raw.catalog.tableAt position = some shape)
    (calm : (Resolved.Statement.query query []).Calm) (single : query.compound = none)
    (limitParameter : query.limitParameter = none) (offsetParameter : query.offsetParameter = none)
    (noOverflow : query.overflowOutcome (Resolved.EvalContext.bound parameters) (db.scanAt position)
      =
      some false)
    (distinct : query.distinctRecordsCertain (Resolved.EvalContext.bound parameters) (db.scanAt position) = true)
    (listed : query.permittedOn 0
      ((db.raw.connection counters).state.counters.view (Resolved.Statement.query query
        []).counterReads)
      parameters db.raw [] = none)
    {post : Except Nat (List (List Value)) → ExecutionContext → Prop}
    (each : ∀ result ∈ query.possibleResults (Resolved.EvalContext.bound parameters) (db.scanAt position),
      ∀ rows, result.arrange rows → ∀ final : ExecutionContext, final.connection = state.connection →
        post (.ok rows) final) :
    (Belay.Sqlite.query script one).check post state := by
  obtain ⟨_, scan⟩ := Database.table_of_catalog schema present
  rw [scan] at noOverflow distinct each
  have database : state.connection.state.database = db.raw := by rw [connected]; rfl
  refine Sql.check_query_catalog_rows_at select head ?_ observed sources present calm single limitParameter
    offsetParameter ?_ ?_ ?_ ?_
  · change state.connection.state.database.catalog = catalog.raw.catalog
    rw [database]
    exact schema
  · rw [database]; assumption
  · rw [database]; assumption
  · rw [connected]; exact listed
  · rw [database]; assumption

end Belay.Sqlite
