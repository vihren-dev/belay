import Belay.Sqlite.Claims.ReadCertificate
import Belay.Sqlite.Claims.QueryLaws

set_option doc.verso true

namespace Belay.Sqlite

open Belay.Sqlite.Model

/-- The query and the subqueries to which a statement resolves on the connection of the database, when
it resolves to a query; {lean}`(none : Option (Resolved.Query × List Resolved.Query))` for a prepare
error or any other statement. The result reads only the catalog of the database. -/
def Database.selectQuery? (db : Database) (statement : Syntax.Statement) :
    Option (Resolved.Query × List Resolved.Query) :=
  match resolveStatement runContext (db.raw.connection {}).resolveState statement with
  | .ok (.query query subqueries, _) => some (query, subqueries)
  | .ok (.createView .., _) | .ok (.createTableAs .., _) | .ok (.createTable .., _) | .ok (.createIndex .., _) | .ok (.createTrigger .., _)
  | .ok (.addColumn .., _) | .ok (.drop .., _) | .ok (.rewrite _, _) | .ok (.dropColumn .., _) | .ok (.begin, _)
  | .ok (.commit, _) | .ok (.rollback, _) | .ok (.insert .., _) | .ok (.update .., _) | .ok (.upsert .., _)
  | .ok (.insertSelect .., _) | .ok (.delete .., _) | .ok (.prepareError _, _) | .ok (.setting .., _)
  | .error _ => none

/-- For every two databases with the same catalog and all counters, the resolution state of the connection
of the first with the counters is that of the connection of the second. Proof sketch: the state reads
only the catalog. -/
theorem Database.resolveState_of_catalog (db catalog : Database) (schema : db.HasCatalog catalog)
    (counters : Counters) : (db.raw.connection counters).resolveState = (catalog.raw.connection {}).resolveState := by
  simp only [Connection.resolveState, Database.Raw.connection]
  rw [show db.raw.catalog = catalog.raw.catalog from schema]

open Belay.Sqlite.Model

/-- For every script of one statement with its values, database, environment, property {lit}`Q`
of a result and property {lit}`E` of a result code: when the output on the new connection equals the output of a query
statement with known clock and counters, and dispatch refuses it
({name}`Resolved.Query.described` is false), then the run of
the script returns neither a result with {lit}`Q` nor an error with {lit}`E`. Proof sketch:
{name}`resolvedStepOutput_select_unready` gives an unmodeled output, which returns neither. -/
theorem Run.send_unready {script : Script} {statement : Syntax.Statement} {parameters : List Value}
    (head : script.statements = [(statement, parameters)]) (db : Database) (env : Env) {query : Resolved.Query}
    {subqueries : List Resolved.Query} {value : Int}
    (observed : (runScriptStep runContext env.clock 0 (db.raw.connection env.counters) statement parameters).output =
      resolvedStepOutput env.clock 0 (db.raw.connection env.counters) parameters (.query query subqueries))
    (clocked : statementClock env.clock 0 (.query query subqueries) = some value)
    (known : (db.raw.connection env.counters).state.counters.firstUnknown
      (Resolved.Statement.query query subqueries).counterReads = none)
    (unready : query.described value
      ((db.raw.connection env.counters).state.counters.view
        (Resolved.Statement.query query subqueries).counterReads)
      parameters db.raw subqueries = false)
    (property : Bags.Ranked (List Value) → Prop) (code : Nat → Prop) :
    ¬ (db.run script env).returnsResult property ∧ ¬ (db.run script env).returnsError code := by
  have one : script.statements.length = 1 := by rw [head]; rfl
  rw [Run.send_returnsResult_iff one, Run.send_returnsError_iff one]
  have same : script.statements[0]'(by rw [one]; exact Nat.one_pos) = (statement, parameters) := by simp [head]
  rw [same, observed]
  rw [resolvedStepOutput_select_unready env.clock 0 _ parameters clocked known unready]
  simp [Output.returnsResult, Output.returnsError]

/-- Failure rule of a run: for every script of one statement with its values, database,
environment, property {lit}`Q` of a result and property {lit}`E` of a result code: when the
step output equals the output of a query statement that is no compound on the new connection, the named query has
a clock value at index zero with known counters, source rows {lit}`source` and a window that binds to the
query {lit}`bound`, no nested subquery has a fallible call, the source does not possibly fail, and
no aggregate of {lit}`bound` over the source rows overflows in any arrangement of the rows
({name}`Resolved.Query.overflowOutcome` gives {lean}`some false`), and {lit}`bound` certainly fails
({name}`Resolved.Query.mustFail`), and each linked reader keeps the raw answer, then

* the run of the script returns no result with {lit}`Q`, and
* it returns an error with {lit}`E` exactly when {lit}`E` holds of the primary code of a failing
  function.

Proof sketch: {name}`resolvedStepOutput_select_mustFail` gives the error output. -/
theorem Run.send_mustFail {script : Script} {statement : Syntax.Statement} {parameters : List Value}
    (head : script.statements = [(statement, parameters)]) (db : Database) (env : Env) {query : Resolved.Query}
    {subqueries : List Resolved.Query} {value : Int} {source : Resolved.SourceRows}
    {bound : Resolved.Query}
    (observed : (runScriptStep runContext env.clock 0 (db.raw.connection env.counters) statement parameters).output =
      resolvedStepOutput env.clock 0 (db.raw.connection env.counters) parameters (.query query subqueries))
    (single : query.compound = none)
    (clocked : statementClock env.clock 0 (.query query subqueries) = some value)
    (known : (db.raw.connection env.counters).state.counters.firstUnknown
      (Resolved.Statement.query query subqueries).counterReads = none)
    (found : query.source ((db.raw.connection env.counters).queryContextAt value parameters query subqueries)
      (db.raw.connection env.counters).state.database = some source)
    (plain : Resolved.subqueriesPlain (query.nestedSubqueries subqueries) = true)
    (sourceCertain : source.fault ≠ .may)
    (window : query.bindWindow parameters = some bound)
    (noOverflow : bound.overflowOutcome
      ((db.raw.connection env.counters).queryContextAt value parameters query subqueries)
        source.rows = some false)
    (mustFail : bound.mustFail ((db.raw.connection env.counters).queryContextAt value parameters query subqueries)
      source.rows = true)
    (property : Bags.Ranked (List Value) → Prop) (code : Nat → Prop)
    (reader : ∀ p, query.readerRoot? subqueries
        ((db.raw.connection env.counters).queryContextAt value parameters query subqueries) =
          some p →
      p.answer ((db.raw.connection env.counters).queryContextAt value parameters query subqueries)
        (db.raw.connection env.counters).state.database none (query.runOn value
          ((db.raw.connection env.counters).state.counters.view
            (Resolved.Statement.query query subqueries).counterReads)
          parameters (db.raw.connection env.counters).state.database subqueries) = none := by
      intro p h
      contradiction) :
    ¬ (db.run script env).returnsResult property ∧
      ((db.run script env).returnsError code ↔ code ExecutionError.functionError.primaryCode) := by
  have one : script.statements.length = 1 := by rw [head]; rfl
  rw [Run.send_returnsResult_iff one, Run.send_returnsError_iff one]
  have same : script.statements[0]'(by rw [one]; exact Nat.one_pos) = (statement, parameters) := by simp [head]
  rw [same, observed]
  rw [resolvedStepOutput_select_mustFail env.clock 0 _ parameters single clocked known found plain sourceCertain window
    noOverflow mustFail reader]
  simp [Output.returnsResult, Output.returnsError]

/-- Prepare-error rule: for every script of one statement with its values, proof that it has one
statement, database, environment, property {lit}`Q` of a result and property {lit}`E` of a result
code: when the step output equals the output of a prepare error on the connection of the environment, then

* the run of the program {name}`query` of the script returns no result with {lit}`Q`
  ({name}`Run.returnsResult`), and
* it returns an error with {lit}`E` ({name}`Run.returnsError`) exactly when {lit}`E` holds of the
  primary code of that prepare error ({name}`ExecutionError.primaryCode`).

The rule holds for every environment: the statement reads no clock and no counter. Proof sketch:
the assumed output equality and {name}`resolvedStepOutput_prepareError`
gives the error output. -/
theorem Run.query_prepareError {script : Script} {statement : Syntax.Statement} {parameters : List Value}
    (head : script.statements = [(statement, parameters)]) (one : script.statements.length = 1) (db : Database)
    (env : Env) {error : PrepareError}
    (observed : (runScriptStep runContext env.clock 0 (db.raw.connection env.counters) statement parameters).output =
      resolvedStepOutput env.clock 0 (db.raw.connection env.counters) parameters (.prepareError error))
    (property : Bags.Ranked (List Value) → Prop) (code : Nat → Prop) :
    ¬ (db.run (Belay.Sqlite.query script one) env).returnsResult property ∧
      ((db.run (Belay.Sqlite.query script one) env).returnsError code ↔
        code (ExecutionError.prepare error).primaryCode) := by
  rw [Run.query_returnsResult_iff one, Run.query_returnsError_iff one]
  have same : script.statements[0]'(by rw [one]; exact Nat.one_pos) = (statement, parameters) := by simp [head]
  rw [same, observed]
  rw [resolvedStepOutput_prepareError]
  simp [Output.returnsResult, Output.returnsError]

open Belay.Sqlite.Model

/-- A calm statement is decided by the check of each of its expressions ({name}`Resolved.Expr.Calm`). -/
instance (statement : Resolved.Statement) : Decidable statement.Calm :=
  inferInstanceAs (Decidable (∀ expression ∈ statement.clockExpressions, expression.Calm))

/-- The cells of a row that NOT NULL columns forbid to be NULL: with one flag for each column, true for
a NOT NULL column, each cell under a true flag is not NULL. Cells past the flags, and flags past the
cells, require nothing. -/
def NotNullCells : List Bool → List Value → Prop
  | true :: flags, value :: values => value ≠ .null ∧ NotNullCells flags values
  | false :: flags, _ :: values => NotNullCells flags values
  | [], _ | _ :: _, [] => True

/-! From {lit}`Holds`, {lit}`Empty` and {lit}`Fails` to the model's query (ADR 0017, S4): the
output of a script that starts with a statement is the output of the step of that statement
({name}`Belay.Sqlite.Model.runScriptStep_output`), and when resolution turns the statement into a
query, the claims are statements about the source rows of that query, its run and its one result.
The query forms in the modules after this one give the resolved query and these three facts. -/

/-- For every query script whose observed output equals the output of the query
{lit}`query` (without a clock read and without a counter read that is unknown), whose source rows
{lit}`source` and bound window {lit}`bound` exist: {lit}`Holds` of the script on the database means
that the model describes the query (its subqueries are plain and the readiness check
{name}`Resolved.Query.readinessWith` does not refuse it, and the meaning covers it,
{name}`Resolved.Query.coveredWith`, or its {lit}`DISTINCT` is settled,
{name}`Resolved.Query.distinctSettled`), the run of the query has no window mismatch, no
overflow and no fault, and the one result of the bound query has a row. The query must have no
permitted output ({name}`Resolved.Query.permittedOn`). Assume block dispatch.
Proof sketch: the observed output
equation and {name}`resolvedStepOutput_query_hasRows`. -/
theorem Holds.iff_query {script : Script} {db : Database} {isQuery : script.isQuery = true}
    {parameters : List Value}
    {query bound : Resolved.Query} {subqueries : List Resolved.Query}
    {source : Resolved.SourceRows}
    (observed : script.outputOn db = some (resolvedStepOutput none 0 db.raw.connection parameters
      (.query query subqueries)))
    (noClock : (Resolved.Statement.query query subqueries).readsClock = false)
    (known : db.raw.connection.state.counters.firstUnknown (Resolved.Statement.query query subqueries).counterReads = none)
    (found : query.source (db.raw.connection.queryContext parameters query subqueries) db.raw = some source)
    (window : query.bindWindow parameters = some bound)
    (listed : query.permittedOn 0
      (db.raw.connection.state.counters.view (Resolved.Statement.query query
        subqueries).counterReads)
      parameters db.raw subqueries = none)
    (dispatch : query.nestedAnswer subqueries (db.raw.connection.queryContext parameters query
      subqueries) db.raw none (query.runOn 0
        (db.raw.connection.state.counters.view (Resolved.Statement.query query
          subqueries).counterReads)
        parameters db.raw subqueries) = none := by rfl) :
    Holds script db isQuery ↔
      Resolved.subqueriesPlain (query.nestedSubqueries subqueries) = true ∧
        query.readinessWith (db.raw.connection.queryContext parameters query subqueries) source
          (query.run (db.raw.connection.queryContext parameters query subqueries) source.rows) ≠
            .refused ∧
        (query.coveredWith subqueries || query.distinctSettled
          (db.raw.connection.queryContext parameters query subqueries) source.rows) = true ∧
        (query.run (db.raw.connection.queryContext parameters query subqueries) source.rows).mismatch = false ∧
        (query.run (db.raw.connection.queryContext parameters query subqueries) source.rows).overflow = false ∧
        (query.run (db.raw.connection.queryContext parameters query subqueries) source.rows).fault = .none ∧
        bound.results (db.raw.connection.queryContext parameters query subqueries) source.rows ≠ [] := by
  rw [Holds.iff_of_outputOn
    observed isQuery]
  exact resolvedStepOutput_query_hasRows 0 db.raw.connection parameters query bound subqueries
    source noClock known dispatch found window listed

/-- For every query script whose observed output equals the output of the query
{lit}`query` (as for {name}`Holds.iff_query`): {lit}`Empty` of the script on the database means that
the model describes the query, the run has no window mismatch, no overflow and no fault, and the
one result of the bound query has no row. The query must have no permitted output.
Assume block dispatch. Proof sketch: the
observed output equation and {name}`resolvedStepOutput_query_hasNoRows`. -/
theorem Empty.iff_query {script : Script} {db : Database} {isQuery : script.isQuery = true}
    {parameters : List Value}
    {query bound : Resolved.Query} {subqueries : List Resolved.Query}
    {source : Resolved.SourceRows}
    (observed : script.outputOn db = some (resolvedStepOutput none 0 db.raw.connection parameters
      (.query query subqueries)))
    (noClock : (Resolved.Statement.query query subqueries).readsClock = false)
    (known : db.raw.connection.state.counters.firstUnknown (Resolved.Statement.query query subqueries).counterReads = none)
    (found : query.source (db.raw.connection.queryContext parameters query subqueries) db.raw = some source)
    (window : query.bindWindow parameters = some bound)
    (listed : query.permittedOn 0
      (db.raw.connection.state.counters.view (Resolved.Statement.query query
        subqueries).counterReads)
      parameters db.raw subqueries = none)
    (dispatch : query.nestedAnswer subqueries (db.raw.connection.queryContext parameters query
      subqueries) db.raw none (query.runOn 0
        (db.raw.connection.state.counters.view (Resolved.Statement.query query
          subqueries).counterReads)
        parameters db.raw subqueries) = none := by rfl) :
    Empty script db isQuery ↔
      Resolved.subqueriesPlain (query.nestedSubqueries subqueries) = true ∧
        query.readinessWith (db.raw.connection.queryContext parameters query subqueries) source
          (query.run (db.raw.connection.queryContext parameters query subqueries) source.rows) ≠
            .refused ∧
        (query.coveredWith subqueries || query.distinctSettled
          (db.raw.connection.queryContext parameters query subqueries) source.rows) = true ∧
        (query.run (db.raw.connection.queryContext parameters query subqueries) source.rows).mismatch = false ∧
        (query.run (db.raw.connection.queryContext parameters query subqueries) source.rows).overflow = false ∧
        (query.run (db.raw.connection.queryContext parameters query subqueries) source.rows).fault = .none ∧
        bound.results (db.raw.connection.queryContext parameters query subqueries) source.rows = [] := by
  rw [Empty.iff_of_outputOn
    observed isQuery]
  exact resolvedStepOutput_query_hasNoRows 0 db.raw.connection parameters query bound subqueries
    source noClock known dispatch found window listed

/-- For every query script whose observed output equals the output of the query
{lit}`query` (as for {name}`Holds.iff_query`, without a bound window): {lit}`Fails` of the script on
the database means that the model describes the query (with the test
{name}`Resolved.Query.refusesDistinct` for a statement that the meaning does not cover) and the
run has a window mismatch, an overflow or a failing function. Assume block dispatch.
Proof sketch: the observed output
equation and {name}`resolvedStepOutput_query_isError`. -/
theorem Fails.iff_query {script : Script} {db : Database} {isQuery : script.isQuery = true}
    {parameters : List Value}
    {query : Resolved.Query} {subqueries : List Resolved.Query}
    {source : Resolved.SourceRows}
    (observed : script.outputOn db = some (resolvedStepOutput none 0 db.raw.connection parameters
      (.query query subqueries)))
    (noClock : (Resolved.Statement.query query subqueries).readsClock = false)
    (known : db.raw.connection.state.counters.firstUnknown (Resolved.Statement.query query subqueries).counterReads = none)
    (found : query.source (db.raw.connection.queryContext parameters query subqueries) db.raw = some
      source)
    (dispatch : query.nestedAnswer subqueries (db.raw.connection.queryContext parameters query
      subqueries) db.raw none (query.runOn 0
        (db.raw.connection.state.counters.view (Resolved.Statement.query query
          subqueries).counterReads)
        parameters db.raw subqueries) = none := by rfl) :
    Fails script db isQuery ↔
      Resolved.subqueriesPlain (query.nestedSubqueries subqueries) = true ∧
        query.readinessWith (db.raw.connection.queryContext parameters query subqueries) source
          (query.run (db.raw.connection.queryContext parameters query subqueries) source.rows) ≠
            .refused ∧
        (query.coveredWith subqueries || !query.refusesDistinct
          (db.raw.connection.queryContext parameters query subqueries) source.rows
          (query.run (db.raw.connection.queryContext parameters query subqueries) source.rows)) =
            true ∧
        ((query.run (db.raw.connection.queryContext parameters query subqueries) source.rows).mismatch = true ∨
        (query.run (db.raw.connection.queryContext parameters query subqueries) source.rows).overflow = true ∨
        (query.run (db.raw.connection.queryContext parameters query subqueries) source.rows).fault = .must) := by
  rw [Fails.iff_of_outputOn
    observed isQuery]
  exact resolvedStepOutput_query_isError 0 db.raw.connection parameters query subqueries source
    noClock known dispatch found

open Belay.Sqlite.Model

/-- The rows of the table at a catalog position, each as its values in column order, in the order of a
full scan; no rows when the position has no table. For example, {lit}`db.scanAt 0` is the rows of the
first table of the catalog. -/
def Database.scanAt (db : Database) (position : Nat) : List (List Value) :=
  ((db.raw.table position).map Resolved.sourceRows).getD []

/-- For every database {lit}`db`, database {lit}`catalog` whose catalog {lit}`db` has, and catalog
position with the table {lit}`shape` in the catalog: {lit}`db` has at the position the table of
{lit}`shape` with its stored rows, and the scanned rows at the position ({name}`Database.scanAt`) are
the rows of that table ({name}`Resolved.sourceRows`). Proof sketch: the two databases have the same
catalog. -/
theorem Database.table_of_catalog {db catalog : Database} (schema : db.HasCatalog catalog) {position : Nat}
    {shape : CatalogTable} (present : catalog.raw.catalog.tableAt position = some shape) :
    db.raw.table position = some { shape, rows := db.raw.rows.getD position [] } ∧
      db.scanAt position = Resolved.sourceRows { shape, rows := db.raw.rows.getD position [] } := by
  have table : db.raw.table position = some { shape, rows := db.raw.rows.getD position [] } := by
    simp [Database.table, show db.raw.catalog = catalog.raw.catalog from schema, present]
  exact ⟨table, by simp [Database.scanAt, table]⟩

/-- Source rule of a scan: for every database {lit}`db`, database {lit}`catalog` whose catalog
{lit}`db` has, catalog position with the table {lit}`shape` in the catalog, and scanned row of
{lit}`db` at the position ({name}`Database.scanAt`), the row has one cell for each column of
{lit}`shape`, and no cell of a NOT NULL column is NULL ({name}`NotNullCells`). Proof sketch: the
scanned row is the values of a stored row, which the validity of {lit}`db` makes as wide as the table
and keeps from NULL in a NOT NULL column. -/
theorem Database.mem_scanAt {db catalog : Database} (schema : db.HasCatalog catalog) {position : Nat}
    {shape : CatalogTable} (present : catalog.raw.catalog.tableAt position = some shape) {row : List Value}
    (member : row ∈ db.scanAt position) :
    row.length = shape.columns.length ∧ NotNullCells (shape.columns.map (·.notNull)) row := by
  have table : db.raw.table position = some { shape, rows := db.raw.rows.getD position [] } := by
    simp [Database.table, show db.raw.catalog = catalog.raw.catalog from schema, present]
  simp only [Database.scanAt, table, Option.map_some, Option.getD_some] at member
  obtain ⟨stored, storedIn, rfl⟩ := (mem_sourceRows_iff _ _).mp member
  have wide := db.valid.admitted.rowsWide position _ table stored storedIn
  refine ⟨wide, ?_⟩
  have cells : ∀ (index : Nat) (column : CatalogColumn) (value : Value), shape.columns[index]? = some column →
      stored.values[index]? = some value → column.notNull = true → value ≠ .null := fun index column value =>
    db.notNull position _ table stored storedIn index column value
  clear wide storedIn table
  generalize stored.values = values at cells
  generalize shape.columns = columns at cells
  induction columns generalizing values with
  | nil => simp [NotNullCells]
  | cons column columns step =>
    cases values with
    | nil => cases column.notNull <;> simp [NotNullCells]
    | cons value values =>
      have rest := step values fun index => cells (index + 1)
      cases required : column.notNull
      · simpa [NotNullCells, required] using rest
      · simpa [NotNullCells, required] using And.intro (cells 0 column value rfl rfl required) rest

end Belay.Sqlite
