import Belay.Sqlite.Claims.SelectResults
import Belay.Sqlite.Claims.Catalog
import Belay.Sqlite.Tactics.SelectExecution
import Belay.Sqlite.Tactics.SelectRules

set_option doc.verso true

/-! A check of a SELECT at a reached context can use any property of the rows returned
by its modeled step. This applies after earlier statements and across result choices. -/

namespace Belay.Sqlite

open Belay.Sqlite.Model

/-- For every one-statement script, statement, parameter values, starting context, row
property and postcondition, {name}`query` checks the postcondition at that context if:
* {name}`Script.isSelect` holds and the script consists of that statement with those values;
* the output of {name}`runScriptStep` at the starting clock, index and connection satisfies
  {name}`Output.returnsResult` for the property of the rows of a result in the order of its sample
  ({name}`sampleRows`): every choice returns a ranked result whose sample rows have the property;
* for every row list satisfying the property, including lists outside the actual outputs,
  the postcondition holds for its successful result at every context with the starting connection.

An error requires no postcondition proof because the output premise excludes it. Proof sketch:
apply {name}`Sql.check_query_select` and {name}`OutputChoice.forall_queryResult_of_returnsResult`.
-/
theorem Sql.check_query_of_step_rows {script : Script} {one : script.statements.length = 1}
    {statement : Syntax.Statement} {parameters : List Value} (select : script.isSelect = true)
    (head : script.statements = [(statement, parameters)]) (state : ExecutionContext)
    {property : List (List Value) → Prop}
    (returns : (runScriptStep runContext state.clock state.index state.connection statement parameters).output.returnsResult
      (runScriptPermits runContext state.clock state.index state.connection statement parameters)
      fun result => property (sampleRows result))
    {post : Except Nat (List (List Value)) → ExecutionContext → Prop}
    (holds : ∀ rows, property rows → ∀ final : ExecutionContext, final.connection = state.connection →
      post (.ok rows) final) : (query script one).check post state := by
  obtain ⟨values, columns, from_, joins, filter, groupBy, orderBy, limit, offset, nested, having, distinct, compound,
    same⟩ := Script.select_shape select
  obtain ⟨rfl, rfl⟩ : statement = .select columns from_ joins filter groupBy orderBy limit offset nested having
      distinct compound ∧ parameters = values := by simpa [head] using same
  cases step : runScriptStep runContext state.clock state.index state.connection
      (.select columns from_ joins filter groupBy orderBy limit offset nested having distinct compound) parameters with
  | ended reason =>
    rw [step] at returns
    simp [RunStep.output, Output.returnsResult] at returns
  | continued output next others =>
    refine Sql.check_query_select head rfl ⟨output, next, others, step⟩ fun selected choice => ?_
    rw [step] at returns choice
    have each := OutputChoice.forall_queryResult_of_returnsResult
      _ returns selected choice
    revert each
    cases queryResult selected with
    | ok rows => exact fun member => holds rows member _ rfl
    | error _ => exact False.elim

open Model Model.Resolved

/-- For any database, environment and script with one SELECT, assume:
* The database shares the supplied catalog. The statement resolves on that catalog to a calm query
  without subqueries or a compound.
* The only source is the table at the given catalog position. The window has literal bounds.
* The overflow test gives {lean}`some false` on the scan with the bound parameters.
* The property holds for the canonical form of every ranked result in the block meaning on the bag
  of the scan in that context.

Then the run returns a result with the property ({name}`Run.returnsResult`). This covers the
sample and every admitted result of a permitted output. Proof sketch:
{name}`Connection.readyRead_of_catalog` supplies resolution and readiness.
{name}`runScriptStep_query_meaning` identifies each listed or admitted result with a canonical
block result, and {name}`runScriptPermits_of_output` includes the permitted sample. -/
theorem Run.query_returns_ready_catalog {script : Script} {one : script.statements.length = 1}
    {statement : Syntax.Statement} {parameters : List Value}
    (head : script.statements = [(statement, parameters)] := by rfl)
    (select : statement.asQuery?.isSome = true := by rfl) {db catalog : Database} {env : Env}
    (schema : db.HasCatalog catalog) {selected : Resolved.Query} {after : ResolveState}
    (resolved : resolveStatement runContext (catalog.raw.connection {}).resolveState statement =
      .ok (.query selected [], after) := by rfl)
    {position : Nat} {shape : CatalogTable}
    (sources : selected.sources = [.first position] := by rfl)
    (present : catalog.raw.catalog.tableAt position = some shape := by rfl)
    (calm : (Statement.query selected []).Calm := by
      unfold Belay.Sqlite.Model.Resolved.Statement.Calm
      decide)
    (single : selected.compound = none := by rfl)
    (limitParameter : selected.limitParameter = none := by rfl)
    (offsetParameter : selected.offsetParameter = none := by rfl)
    (noOverflow : selected.overflowOutcome (Resolved.EvalContext.bound parameters)
      (db.scanAt position) = some false := by
        exact Belay.Sqlite.Model.Resolved.Query.overflowOutcome_of_sumFree rfl _)
    (clean : selected.withoutExpressionSubqueries = true := by rfl)
    {property : Bags.Ranked ResultRow → Prop}
    (each : ∀ meant, selected.meaningOn (Resolved.EvalContext.bound parameters)
      (Bags.Bag.ofList (db.scanAt position)) meant → property meant.canon) :
    (db.run (query script one) env).returnsResult property := by
  have found := Database.source_first_of_catalog schema present sources
    (Resolved.EvalContext.bound parameters)
  have covered : selected.coveredWith [] = true := by
    simp [Resolved.Query.coveredWith, single, sources, Resolved.QuerySource.first]; rfl
  obtain ⟨_, resolvedHere, context, ready⟩ := Connection.readyRead_of_catalog
    (connection := db.raw.connection env.counters) (catalog := catalog) schema select resolved
    calm covered (Resolved.Query.bindWindow_literal parameters selected limitParameter
      offsetParameter) found (by simp) noOverflow
  rw [Run.query_returnsResult_iff one]
  have entry : script.statements[0]'(by rw [one]; decide) = (statement, parameters) := by
    simp [head]
  rw [entry]
  obtain ⟨output, next, others, step, ⟨sample, shows⟩, admits⟩ :=
    runScriptStep_query_meaning resolvedHere (by simp [statementClock, calm.readsClock])
      ready.known (fun _ => clean) covered ready.readiness (index := 0) (clock := env.clock)
  have holds result (allowed : (output = .rows result ∨
      ∃ choices, output = .oneOf choices ∧ result ∈ choices) ∨
      runScriptPermits runContext env.clock 0 (db.raw.connection env.counters)
        statement parameters result) : property result := by
    obtain ⟨meant, meaning, rfl⟩ := (admits result).mp allowed
    rw [context] at meaning
    exact each meant ((Resolved.Query.meaning_iff single (by rw [sources]; rfl) (by simp [clean]) found meant).mp meaning)
  rw [step]
  rcases shows with rfl | rfl | ⟨rest, rfl⟩
  · exact holds sample (.inl (.inl rfl))
  · exact ⟨holds sample (.inr (runScriptPermits_of_output (by
        intro q subs after h _
        rw [resolvedHere] at h
        cases h
        exact clean) (by rw [step]; rfl))),
      fun result permitted => holds result (.inr permitted)⟩
  · exact ⟨List.cons_ne_nil _ _, fun result member =>
      holds result (.inl (.inr ⟨_, rfl, member⟩))⟩

/-! The rules of a calm SELECT over one table in a check ({lit}`Sql.check`): at any context whose
connection has a fixed catalog, for example the context that a write reached, and
at a context whose connection is that of a database with the catalog
({name}`Belay.Sqlite.Database.HasCatalog`). The second is the rule of
{lit}`Run.query_returns_catalog_rows` for a check: {lit}`sql_run` gives the check of a SELECT in a
program to the procedure of {lit}`sql_select`, which starts with these rules. -/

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
  the query has no overflow in any arrangement ({lit}`Query.overflowOutcome`) and gives
  no permitted result ({lit}`Query.permittedOn`);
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
    noOverflow listed _).2 fun result member => ⟨result, member, arrange_sampleRows result⟩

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
  statement, the query has no overflow in any arrangement ({lit}`Query.overflowOutcome`) and gives
  no permitted result ({lit}`Query.permittedOn`);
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
  rw [scan] at noOverflow each
  have database : state.connection.state.database = db.raw := by rw [connected]; rfl
  refine Sql.check_query_catalog_rows_at select head ?_ observed sources present calm single limitParameter
    offsetParameter ?_ ?_ ?_
  · change state.connection.state.database.catalog = catalog.raw.catalog
    rw [database]
    exact schema
  · rw [database]; assumption
  · rw [connected]; exact listed
  · rw [database]; assumption

end Belay.Sqlite

/-! The built-in rules and evaluation laws of {lit}`sql_select`. Each registration is global, so every
file that imports the tactic has them. The phase rules turn a membership in the results of a query or in
the scanned rows of a table into facts; the evaluation laws ({lit}`sql_select_simp`) are proved equations
that the simplifier uses on these facts and on the goal. An equation that holds only by definition and
that exposes the evaluation of an expression is stated and proved as a theorem, because a definitional
step there makes the kernel unfold the evaluator, which can exceed its recursion depth. -/

namespace Belay.Sqlite.Select

attribute [sql_select_rule execution] Run.query_returns_catalog_rows Sql.check_query_catalog_rows
  Sql.check_query_catalog_rows_at

/- A ready query, with a listed or a permitted output: the goal becomes a goal over the meaning of
the query, which the meaning rules of the other phases read. The rules are tried in the order of
their names, so the catalog rule over the meaning applies only when the rules of listed results do
not. -/
attribute [sql_select_rule execution] Sql.check_query_meaning Sql.check_query_ready_catalog
  Sql.check_query_ready_catalog_sources Run.query_returns_ready_catalog

end Belay.Sqlite.Select
