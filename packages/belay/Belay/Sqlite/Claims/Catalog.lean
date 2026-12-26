import Belay.Sqlite.Claims.Reads
import Belay.Sqlite.Claims.SelectExecutionLaws
import Belay.Sqlite.Claims.Assertions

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
        post (.ok list) (state.next (runScriptStep runContext state.clock state.index state.connection
          statement parameters).output (.rows list) state.connection)) :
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
  ({name}`Bags.Ranked.arrange`), the post holds after the step with that concrete reply
  and the connection of {lit}`state`.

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
        post (.ok list) (state.next (runScriptStep runContext state.clock state.index state.connection
          statement parameters).output (.rows list) state.connection))
    (clean : selected.withoutExpressionSubqueries = true := by rfl) :
    (query script one).check post state := by
  have found := Database.source_first_of_catalog schema present sources
    (Resolved.EvalContext.bound parameters)
  exact Sql.check_query_ready_catalog_sources isStatement isSelect
    (bound := selected) (rows := { rows := db.scanAt position, width := shape.columns.length, fault := .none })
    (catalog := catalog) (by change state.connection.state.database.catalog = _; rwa [connected])
    resolved clean calm
    (by simp [Resolved.Query.coveredWith, single, sources, Resolved.QuerySource.first]; rfl)
    (Resolved.Query.bindWindow_literal parameters selected limitParameter offsetParameter)
    (by rw [connected]; exact found) (by simp) noOverflow reached

/-! Certify schema-only migrations and let a mixed migration supply the remaining row proofs. -/

open Model

/-- For every resolved script, a valid connection with its initial state, and a caller's
invariant that holds initially, the script succeeds if each successful step preserves
the invariant and each position in {name}`ResolveState.uncheckedSteps` is known to
continue with no error in any execution. For other positions the schema certifies
success. Both premises apply only at the corresponding schema prefix and invariant.
At unchecked steps the caller can also use the empty tables that the prefix created and kept.
Proof sketch: carry the created tables and the schema prefix with the caller's invariant. Use the
single-statement schema rule or the caller's success proof at each position. -/
theorem sendStatements_succeeds_mixed {statements : List (Syntax.Statement × List Value)}
    {initial final : ResolveState} {path : List Resolved.Statement} {c : Connection}
    (checked : resolveFrom runContext 0 initial (statements.map Prod.fst) = .ok (path, final))
    (clock : Option Clock) (index : Nat) (start : c.resolveState = initial)
    (valid : c.state.Holds (Database.Valid Profile.pinned)) (Inv : Nat → Connection → Prop) (base : Inv 0 c)
    (preserve : ∀ (n : Nat) (bound : n < statements.length) i (conn : Connection),
      conn.resolveState = initial.atPrefix path n → conn.state.Holds (Database.Valid Profile.pinned) → Inv n conn →
      ∀ output next others, runScriptStep runContext clock i conn statements[n].1 statements[n].2 =
        .continued output next others → ∀ found ∈ (RunStep.continued output next others).executions,
        found.output.isError = false → Inv (n + 1) found.next)
    (remaining : ∀ (n : Nat) (bound : n < statements.length), n ∈ initial.uncheckedSteps path →
      ∀ i (conn : Connection), conn.resolveState = initial.atPrefix path n →
        conn.state.Holds (Database.Valid Profile.pinned) → Inv n conn → initial.CreatedTablesAt path n conn.state.database →
        ∃ output next others, runScriptStep runContext clock i conn statements[n].1 statements[n].2 =
          .continued output next others ∧ ∀ found ∈ (RunStep.continued output next others).executions,
          found.output.isError = false) : (sendStatements statements).SucceedsFrom clock index c := by
  apply sendStatements_succeedsFrom statements
    (fun n conn => conn.resolveState = initial.atPrefix path n ∧ Inv n conn ∧ initial.CreatedTablesAt path n conn.state.database) clock index c valid
    ⟨start, base, by intro _ _ _ h; contradiction⟩
  intro n bound i conn admitted held
  have atStmt : (statements.map Prod.fst)[n]? = some statements[n].1 := by simp [bound]
  obtain ⟨r, atR, resolution⟩ := resolveFrom_atPrefix checked atStmt
  rw [← held.1] at resolution
  have success : ∃ output next others, runScriptStep runContext clock i conn statements[n].1 statements[n].2 =
      .continued output next others ∧ ∀ found ∈ (RunStep.continued output next others).executions,
      found.output.isError = false := by
    cases flag : r.succeedsBySchema (initial.atPrefix path n) with
    | false => exact remaining n bound (ResolveState.mem_uncheckedSteps atR flag) i conn held.1 admitted held.2.1 held.2.2
    | true =>
      rw [← held.1] at flag
      obtain ⟨output, next, step, ok⟩ := runScriptStep_succeedsBySchema (clock := clock) (index := i)
        (parameters := statements[n].2) admitted resolution flag
      exact ⟨output, next, [], step, by simpa [RunStep.executions] using ok⟩
  obtain ⟨output, next, others, step, all⟩ := success
  refine ⟨output, next, others, step, fun found member => ?_⟩
  have ok := all found member
  exact ⟨ok, runScriptStep_resolveState resolution step member ok,
    preserve n bound i conn held.1 admitted held.2.1 output next others step found member ok,
    runScriptStep_createdTables atR held.1 resolution held.2.2 step member ok⟩

/-- Check that the script resolves on the given schema and every step passes the
single-statement success check. A false result leaves the success claim open. -/
def Script.succeedsBySchema (script : Script) (schema : Database) : Bool :=
  let initial := schema.raw.connection.resolveState
  match resolveFrom runContext 0 initial (script.statements.map Prod.fst) with
  | .ok (path, _) => (initial.uncheckedSteps path).isEmpty
  | .error _ => false

/-- A script that passes {name}`Script.succeedsBySchema` succeeds on every database
of the given schema, for each complete environment. Use kernel evaluation for a
concrete schema and migration. Proof sketch: the mixed-script law has an empty
list of row-dependent positions and needs only the trivial invariant. -/
theorem Script.succeeds_of_schema {script : Script} {schema : Database}
    (check : script.succeedsBySchema schema = true) : Succeeds script (·.HasCatalog schema) := by
  simp only [Script.succeedsBySchema] at check
  split at check <;> try contradiction
  rename_i path final checked
  intro db pre env complete
  have start : (db.raw.connection env.counters).resolveState = schema.raw.connection.resolveState := by
    simp [Database.Raw.connection, Connection.resolveState, Database.HasCatalog] at pre ⊢
    exact pre
  apply sendStatements_succeeds_mixed checked env.clock 0 start
    ⟨db.valid, fun _ saved => by simp [Database.Raw.connection] at saved⟩ (fun _ _ => True) trivial
  · intros; trivial
  · intro n bound mem
    simp [List.isEmpty_iff.mp check] at mem

open Belay.Sqlite.Model

/-- For every one-statement query script, parameter values and databases with the same catalog,
suppose the following conditions hold:
* Its SELECT statement resolves on the catalog to a calm query without subqueries or a compound.
* The only source is the table at a position where the catalog contains the given table shape.
* Neither LIMIT nor OFFSET is a parameter.
* The overflow test in the context of the values gives {lean}`some false` on the scanned rows
  at that position in the database ({name}`Database.scanAt`).

Then the script does not fail on that database ({name}`Fails`), and the test for an output that
ends the run gives false ({name}`Script.outputOn`, {name}`Output.endsRun`).
Proof sketch: {name}`Connection.readyRead_of_catalog` gives the readiness on the connection of
{lit}`db`, so the step continues with an output that shows a result
({name}`runScriptStep_query_meaning`); such an output is no error and does not end the run
({name}`Output.Shows.isError_endsRun`). -/
theorem Script.outputOn_ready_catalog {script : Script} (query : script.isQuery = true)
    {statement : Syntax.Statement} {parameters : List Value}
    (isStatement : script.statements = [(statement, parameters)])
    (select : statement.asQuery?.isSome = true) {db catalog : Database}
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
    (clean : selected.withoutExpressionSubqueries = true := by rfl) :
    ¬ Fails script db query ∧ (script.outputOn db).any Output.endsRun = false := by
  have covered : selected.coveredWith [] = true := by
    simp [Resolved.Query.coveredWith, single, sources, Resolved.QuerySource.first]; rfl
  obtain ⟨_, resolvedHere, _, ready⟩ :=
    Connection.readyRead_of_catalog (connection := db.raw.connection) (catalog := catalog) schema
      select resolved calm covered
      (Resolved.Query.bindWindow_literal parameters selected limitParameter offsetParameter)
      (Database.source_first_of_catalog schema present sources _) (by simp) noOverflow
  obtain ⟨output, next, others, step, ⟨_, shows⟩, -⟩ :=
    runScriptStep_query_meaning (clock := none) (index := 0) resolvedHere
      (by simp [statementClock, calm.readsClock]) (calm.firstUnknown _) (fun _ => clean) covered ready.readiness
  obtain ⟨statement', values', one, found⟩ := Script.outputOn_isQuery query db
  rw [isStatement, List.cons.injEq, Prod.mk.injEq] at one
  obtain ⟨⟨rfl, rfl⟩, -⟩ := one
  rw [step] at found
  simp only [RunStep.output] at found
  have ⟨notError, notEnds⟩ := shows.isError_endsRun
  refine ⟨fun fails => ?_, by simp [found, notEnds]⟩
  rw [Fails, Script.returnsError_of_outputOn query found] at fails
  cases output <;> simp_all [Output.returnsError, Output.isError]

/-! The success rule of a calm SELECT over one table, over a catalog (ADR 0035, D9): when the read
meets the premises of {name}`Belay.Sqlite.Script.outputOn_ready_catalog`, its output neither
fails nor ends the run. This holds for listed and permitted results
({name}`Belay.Sqlite.Model.Output.permitted`). With
{name}`Belay.Sqlite.Succeeds.of_query` it gives the success of the read. -/

end Belay.Sqlite
