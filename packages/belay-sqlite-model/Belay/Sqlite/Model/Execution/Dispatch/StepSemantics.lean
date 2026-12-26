module

public import Belay.Sqlite.Model.Execution.State.SqlState
import Belay.Sqlite.Model.Execution.Dispatch.Materialize
public import Belay.Sqlite.Model.Query.Exec
public import Belay.Sqlite.Model.Resolution.Exec -- shake: keep (ADR 0036 D4)
import Belay.Sqlite.Model.Execution.Dispatch.WriteExecution
import Belay.Sqlite.Model.Mutation.Exec -- shake: keep (ADR 0036 D4)

public section

set_option doc.verso true

/-! Errors, outcomes and the definition steps of the execution semantics, which
runs resolved statements. Resource failures and crashes are outside this model. -/

namespace Belay.Sqlite.Model

/-- The effect of a query with its run ({name}`Resolved.Query.runOn`): it changes nothing; it
fails with {lean}`ExecutionError.datatypeMismatch` when a value of its window is not an integer
({name}`Resolved.QueryRun.mismatch`), else with {lean}`ExecutionError.integerOverflow` when it
overflows, else with
{lean}`ExecutionError.functionError` when its fault is {lean}`Resolved.Fault.must`, and
otherwise succeeds, also without a run. -/
def queryEffect (database : Database) : Option (Resolved.SourceRows × Resolved.QueryRun) → Effect
  | some (_, run) =>
    if run.mismatch then .error (.datatypeMismatch, database)
    else if run.overflow then .error (.integerOverflow, database)
    else if run.fault == .must then .error (.functionError, database)
    else .ok database
  | none => .ok database

/-- The effect of a dispatched SELECT. A definite failure reports its error. A linked success
or refusal preserves the database. Readiness reports the refusal separately. Without a linked
answer, use {name}`queryEffect`. -/
def dispatchedEffect (database : Database) (ran : Option (Resolved.SourceRows × Resolved.QueryRun))
    :
    Option Resolved.NestedAnswer → Effect
  | some .overflow => .error (.integerOverflow, database)
  | some .function => .error (.functionError, database)
  | some .mismatch => .error (.datatypeMismatch, database)
  | some (.rows ..) | some .refused => .ok database
  | none => queryEffect database ran

/-- Evaluate a generated column over the existing logical row. Its dependencies have
already been computed by earlier writes, schema extensions or import. -/
def addedGeneratedValue (how : GeneratedColumn) (row : Row) : Value :=
  LiteralData.generatedValue how.expression row.values

/-- Check each old row in scan order, stopping at SQLite's first reported error. A STORED
addition has an earlier empty-table check. No row or catalog edit is visible on failure. -/
def generatedFailure (table : Table) (column : CatalogColumn) (how : GeneratedColumn) :
    Option GeneratedFailure :=
  if how.stored && !table.rows.isEmpty then some .stored else
  table.scanRows.findSome? fun row =>
    let value := Value.store column.affinity (addedGeneratedValue how row)
    if column.notNull && value == .null then some .notNull
    else if !column.strictType.all (·.fits value) then some .strictType
    else if !column.checks.all (LiteralData.checkHolds (row.appendValues [value])) then some .check
    else none

/-- The effect of CREATE TABLE, ADD COLUMN, DROP, RENAME, a query or a prepare error, without a position
(ADR 0006): the database after it, or the error with the database that it keeps, the
input database for every error here. SQLite refuses a statement with its prepare error. CREATE
TABLE adds the empty table and, on first use, the shared sequence table
({name}`Database.createTableWithSequence`). Generated ADD COLUMN checks the old rows with {name}`generatedFailure`.
Ordinary ADD COLUMN reads the literal default and appends its affinity-applied value to each existing row. A statement that
resolution marked {lit}`refusesPopulated` fails first on a table with
rows, with {lean}`ExecutionError.referenceColumnDefault`, as SQLite compiles that check before the
others. A NOT NULL column with a NULL default fails with {lean}`ExecutionError.nullColumnDefault`
when rows exist, one with a nonconstant default with {lean}`ExecutionError.nonConstantColumnDefault`, and
one whose CHECK constraint an existing row with the default fails with
{lean}`ExecutionError.checkColumnDefault`; an empty table succeeds. Unsupported default readback
returns {lean}`ExecutionError.unmodeled`, which the support check excludes.
CREATE INDEX builds the index over the table's rows (ADR 0014, D1): a unique index whose
key has two conflicting rows ({lit}`LiteralData.uniqueRows`) fails with
{lean}`ExecutionError.constraintViolation` and keeps the catalog. CREATE TRIGGER adds the trigger
to the catalog ({name}`Catalog.createTrigger`) with no rows; CREATE VIEW stores an unresolved definition the same way.
RENAME updates the catalog and sequence ownership ({name}`Database.renameWithSequence`). It fails with
{lean}`ExecutionError.unmodeled` unless the rewritten catalog is the catalog after a change of names
({name}`Catalog.sameOutline`). DROP COLUMN stores the catalog of its statement and removes the cell of the column from each
row of the table ({name}`Database.dropColumn`); it fails with {lean}`ExecutionError.unmodeled` unless
{name}`Database.runsDropColumn`. DROP removes the objects, their rows and their sequence entries ({name}`Database.dropWithSequence`) and does
not fail; the DELETE that DROP TABLE runs first when foreign keys reference the table is part of
the statement's run ({lit}`runStatement`). A setting pragma ({lit}`PRAGMA setting = value`) changes nothing.
CREATE TABLE, VIEW, INDEX or TRIGGER at a position other than the end of the catalog (or over
rows that do not match the catalog), CREATE INDEX of a position without a table, and ADD
COLUMN at a position without a table fail with {lean}`ExecutionError.unmodeled`:
{lit}`resolve` gives no such statement for a conforming database. A query changes nothing: its run over its source rows
({name}`Resolved.Query.run`, {name}`Resolved.Query.source`) fails with
{lean}`ExecutionError.datatypeMismatch` when a value of its window is not an integer, else with
{lean}`ExecutionError.integerOverflow` when it overflows, else with
{lean}`ExecutionError.functionError` when its fault is {lean}`Resolved.Fault.must`, and
otherwise succeeds. Its result rows are not part of the outcome. SQL execution handles transaction control and writes
separately. {lit}`clock` is the statement's clock value, {lit}`counters` are the counters that its
expressions read ({name}`Counters.view`) and {lit}`parameters` are the values
bound to its parameters, which a query's expressions may read; use {lean}`([] : List Value)` for a statement
that binds none. -/
def step (clock : Int) (counters : Counters) (parameters : List Value) (statement : Resolved.Statement) (database : Database) : Effect :=
  match statement with
  | .createTable target name table =>
    if target == database.catalog.length && database.rows.length == database.catalog.length then
      .ok (database.createTableWithSequence name table)
    else .error (.unmodeled, database)
  | .addColumn target column refusesPopulated => match database.table target with
    | none => .error (.unmodeled, database)
    | some table =>
      if refusesPopulated && !table.rows.isEmpty then .error (.referenceColumnDefault, database)
      else if let some how := column.generated then
        match generatedFailure table column how with
        | some failure => .error (.generatedColumn failure, database)
        | none => .ok (database.extendColumn target column (addedGeneratedValue how))
      else if column.nonConstantDefault then
        if table.rows.isEmpty then .ok (database.addColumn target column .null)
        else .error (.nonConstantColumnDefault, database)
      else match readDefaultValue column with
      | .error _ => .error (.unmodeled, database)
      | .ok value =>
        if column.notNull && value == .null && !table.rows.isEmpty then
          .error (.nullColumnDefault, database)
        else if !table.rows.all (fun row => column.checks.all
            (LiteralData.checkHolds { row with values := row.values ++ [value] })) then
          .error (.checkColumnDefault, database)
        else .ok (database.addColumn target column value)
  | .createIndex target name index =>
    if target == database.catalog.length && database.rows.length == database.catalog.length then
      match database.table index.table with
      | none => .error (.unmodeled, database)
      | some table =>
        if index.unique && !LiteralData.uniqueRows index.uniqueKey table.rows then
          .error (.constraintViolation, database)
        else .ok { catalog := database.catalog.createIndex name index, rows := database.rows ++ [[]] }
    else .error (.unmodeled, database)
  | .createView target name view =>
    if target == database.catalog.length && database.rows.length == database.catalog.length then
      .ok { catalog := database.catalog.createView name view, rows := database.rows ++ [[]] }
    else .error (.unmodeled, database)
  | .createTrigger target name trigger =>
    if target == database.catalog.length && database.rows.length == database.catalog.length then
      .ok { catalog := database.catalog.createTrigger name trigger, rows := database.rows ++ [[]] }
    else .error (.unmodeled, database)
  | .drop positions _ => .ok (database.dropWithSequence positions)
  | .rewrite renamed =>
    if database.catalog.sameOutline renamed then .ok (database.renameWithSequence renamed)
    else .error (.unmodeled, database)
  | .dropColumn target index stored =>
    if database.runsDropColumn target index stored then .ok (database.dropColumn target index stored)
    else .error (.unmodeled, database)
  | .setting .. => .ok database
  | .prepareError error => .error (.prepare error, database)
  | .query query subqueries =>
    let ran := query.runOn clock counters parameters database subqueries
    let ctx := Resolved.statementContext clock counters parameters database subqueries
    dispatchedEffect database ran (query.nestedAnswer subqueries ctx database none ran)
  | .createTableAs .. | .begin | .commit | .rollback | .insert .. | .upsert .. | .insertSelect .. | .update .. | .delete .. =>
    .error (.unmodeled, database)

/-! The execution and support check for one resolved SQL statement. -/

/-- Run one statement at a clock value with the counters that it reads and the values bound to its
parameters, computing each
write and query once for its effect and its support check (ADR 0013, D8). The effect: INSERT and UPDATE with ABORT
constraints over the table's keys ({name}`Database.keys`), INSERT with {lit}`ON CONFLICT`
clauses or algorithms row by row ({name}`LiteralData.upsertSteps`), each over the rows at
the clock value ({name}`Resolved.rowsAt`), in the statement's context of its subqueries
({name}`Resolved.statementContext`), DELETE, which removes rows and cannot fail a
constraint, a query ({name}`queryEffect`), and {name}`step` for every other statement. A
position without a table fails as {lean}`ExecutionError.unmodeled`. An error carries the
database that the statement reached: the rows before the failing row of an INSERT with
clauses or algorithms, and the input database for every other error. The support check:
a plain UPDATE with a successful final write passes {name}`LiteralData.updateKeysOrderIndependent`,
INSERT and UPDATE pass the data domain of the table, every write and query the JSON
checks for its expressions, a query the readiness check ({name}`Resolved.Query.readyWith`), no
expression cell of INSERT may fail ({name}`Resolved.cellsReady`), and a statement's subqueries have
no fallible call ({name}`Resolved.subqueriesPlain`), because SQLite may evaluate a subquery for rows
that the model does not reach, except the terms of a compound query
({name}`Resolved.Query.nestedSubqueries`), whose run describes their failures; a position without a
table passes and fails during execution instead. ADD COLUMN must have modeled default readback, a
model restriction, because SQLite accepts such statements. CREATE TABLE passes, as its table has no
rows to violate a constraint (ADR 0014, slice 4), and so do CREATE INDEX, RENAME and the other
statement forms. A write that checks foreign keys (ADR 0018, D4) has the effect of its keys
({name}`insertKeys`, {name}`updateKeys`, {name}`deleteKeys`, {name}`dropKeys`) and passes the
support check when the plain write and the keys both pass it ({name}`StatementRun.withKeys`). A
write with trigger programs (ADR 0018, D5) runs row by row in the same way, with foreign keys on or
off. A query reads the sources of the initial origin from the optional {lit}`initial` database of a
two-state observation ({name}`Resolved.Query.source`); a write ignores it. -/
def runStatement (clock : Int) (counters : Counters) (parameters : List Value) (statement : Resolved.Statement) (database : Database)
    (initial : Option Database := none) (sourceImage : Database := database)
    (images : Option (Schemas Database) := none) : StatementRun :=
  match statement with
  | .insert target rows returning subqueries rules => match database.table target with
    | none => { effect := .error (.unmodeled, database), ready := true }
    | some table =>
      let context := Resolved.statementContext clock counters parameters sourceImage subqueries
      let keys := database.keys target table
      let values := Resolved.rowsAt context table.shape.columns rows
      let result := LiteralData.inserted table values
      let effect := insertOutcome database target keys table values result
      StatementRun.withKeys effect
        (LiteralData.insertReady keys table values result && Resolved.subqueriesPlain subqueries && Resolved.cellsReady context rows &&
          !(returningExpressions returning).any (·.any Resolved.Expr.isFallibleCall))
        (LiteralData.insertCounts effect keys table values)
        (rules.map fun rules => insertKeys rules clock target (database.catalog.writePolicy target table.shape none)
          [] values database subqueries.isEmpty (images := images))
  | .upsert target rows clauses returning algorithm subqueries rules => match database.table target with
    | none => { effect := .error (.unmodeled, database), ready := true }
    | some table =>
      let context := Resolved.statementContext clock counters parameters sourceImage subqueries
      let keys := database.keys target table
      let policy := database.catalog.writePolicy target table.shape algorithm
      let values := Resolved.rowsAt context table.shape.columns rows
      let steps := LiteralData.upsertSteps context keys policy clauses table values
      let summary := LiteralData.upsertSummary table steps
      StatementRun.withKeys (match summary with
          | .ok (result, _) => .ok (database.setRows target result.rows)
          | .error (reason, reached, _) => .error (reason, database.setRows target reached.rows))
        (LiteralData.upsertReady keys table clauses values steps && Resolved.subqueriesPlain subqueries &&
          Resolved.cellsReady context rows && (LiteralData.upsertIndexReady database.catalog target table clauses && upsertJsonReady clauses returning))
        (LiteralData.upsertCounts keys clauses table.shape steps (match summary with
          | .ok _ => none
          | .error (reason, _, _) => some reason))
        (rules.map fun rules => insertKeys rules clock target policy clauses values database subqueries.isEmpty algorithm (images := images))
  | .createTableAs target name shape flexible query subqueries =>
    materializeRun clock counters parameters target name shape flexible query subqueries database sourceImage
  | .insertSelect target cells query clauses returning algorithm subqueries rules =>
    insertSelectRun clock counters parameters target cells query clauses returning algorithm subqueries rules database sourceImage images
  | .update target assignments filter returning subqueries rules => match database.table target with
    | none => { effect := .error (.unmodeled, database), ready := true }
    | some table =>
      let context := Resolved.statementContext clock counters parameters sourceImage subqueries
      let keys := database.keys target table
      let result := LiteralData.updated context table assignments filter
      let effect := updateOutcome database target keys context table assignments filter result
      StatementRun.withKeys effect
        (LiteralData.updateReady keys table assignments result && Resolved.subqueriesPlain subqueries &&
          (!LiteralData.riskyRewrite database.catalog target table && updateJsonReady context table assignments filter returning) &&
          (rules.isSome || !effect.isOk || LiteralData.updateKeysOrderIndependent keys table.rows result.rows))
        (LiteralData.changedCounts effect (table.scanRows.filter (LiteralData.selected context filter)).length)
        (rules.map fun rules => updateKeys context rules target table assignments filter database subqueries.isEmpty (images := images))
  | .delete target filter returning subqueries rules => match database.table target with
    | none => { effect := .error (.unmodeled, database), ready := true }
    | some table =>
      let context := Resolved.statementContext clock counters parameters sourceImage subqueries
      StatementRun.withKeys (.ok (database.setRows target (LiteralData.deleted context table filter).rows))
        (Resolved.subqueriesPlain subqueries && deleteJsonReady context table filter returning)
        (LiteralData.changedCounts (.ok database) (table.scanRows.filter (LiteralData.selected context filter)).length)
        (rules.map fun rules => deleteKeys context rules target table filter database subqueries.isEmpty (images := images))
  | .query query subqueries =>
    let ran := query.runOn clock counters parameters sourceImage subqueries initial
    let ctx := Resolved.statementContext clock counters parameters sourceImage subqueries initial
    let answer := query.nestedAnswer subqueries ctx sourceImage initial ran
    { effect := dispatchedEffect database ran answer
      ready := query.described clock counters parameters sourceImage subqueries initial }
  | .createTable .. => { effect := step clock counters parameters statement database, ready := true }
  | .addColumn _ column _ =>
    { effect := step clock counters parameters statement database,
      ready := column.nonConstantDefault || (readDefaultValue column).toOption.isSome }
  | .drop positions rules =>
    StatementRun.withKeys (step clock counters parameters statement database) true {}
      (rules.map fun rules => dropKeys rules clock positions database images)
  | .createView .. | .createIndex .. | .createTrigger .. | .rewrite _ | .dropColumn .. => { effect := step clock counters parameters statement database, ready := true }
  | .begin | .commit | .rollback | .prepareError _ | .setting .. =>
    { effect := step clock counters parameters statement database, ready := true }

/-- The effect of one statement at a clock value with the counters and the values bound to its
parameters ({name}`runStatement`). This computation does not establish the separate stored-value support
obligation. -/
def literalStep (clock : Int) (counters : Counters) (parameters : List Value) (statement : Resolved.Statement) (database : Database) :
    Effect :=
  (runStatement clock counters parameters statement database).effect

/-- The run of a statement at a clock value on a connection state, with the values bound to its
parameters ({name}`runStatement`): over the database of the state, with the counters of the
state that the statement reads ({name}`Counters.view`) and no others, so that a counter that
the statement does not call cannot change its run. The run is ready only when {name}`runStatement`
is, and the state knows every counter that the statement reads ({name}`Counters.firstUnknown`),
because a statement with an unknown read is not described (ADR 0024, D2). Write the call as
{lit}`SqlState.statementRun state …`, not with dot notation, so that the copy of this file in the model
mutation test ({lit}`tests/conformance_mutation_test.py`) is the code that runs. -/
def SqlState.statementRun (state : SqlState) (clock : Int) (parameters : List Value) (statement : Resolved.Statement)
    (initial : Option Database := none) (sourceImage : Database := state.database)
    (images : Option (Schemas Database) := none) : StatementRun :=
  let run := runStatement clock (state.counters.view statement.counterReads) parameters statement state.database initial sourceImage images
  { run with ready := run.ready && (state.counters.firstUnknown statement.counterReads).isNone }

/-! The run of one resolved statement (ADR 0013, D8): its effect, its support check and its
counts. The transitions of script-directed SQL execution, which use it, are in
{lit}`Dispatch.ScriptExecution.lean`. -/
/-- Whether the model describes the statement with the counters and the values bound to its
parameters on the database ({name}`runStatement`). Use it through the reached-statement script support check. -/
def statementReady (clock : Int) (counters : Counters) (parameters : List Value) (statement : Resolved.Statement) (database : Database) :
    Bool :=
  (runStatement clock counters parameters statement database).ready

end Belay.Sqlite.Model
