module

public import Belay.Sqlite.Model.Execution.Dispatch.ScriptExecution
public import Belay.Sqlite.Model.Execution.Dispatch.StepSemantics
public import Belay.Sqlite.Model.Execution.State.SqlState
import Belay.Sqlite.Model.Resolution.Scope.StatementControlLaws
import all Belay.Sqlite.Model.Execution.Dispatch.ScriptExecution
import all Belay.Sqlite.Model.Execution.Dispatch.StepSemantics
import all Belay.Sqlite.Model.Execution.Frame.ConnectionStateLaws
import all Belay.Sqlite.Model.Execution.State.ScriptRunAllLaws
import all Belay.Sqlite.Model.Execution.State.SqlState

public section

set_option doc.verso true

/-! Structural laws for binding parameter-value lists to statements in a script. -/

namespace Belay.Sqlite.Model

/-- For every statement, rest of the script, list of values and rest of the lists,
{name}`bindValues` of the script and the lists is the pair of the first statement and the first
list, followed by {name}`bindValues` of the rest of the script and the rest of the lists. Proof
sketch: the definition. -/
@[simp] theorem bindValues_cons_cons {α : Type} (statement : α) (rest : List α) (values : List Value)
    (later : List (List Value)) :
    bindValues (statement :: rest) (values :: later) = (statement, values) :: bindValues rest later := by rfl

/-- For every script and list of lists of values, the statements of {name}`bindValues` are the
script. Proof sketch: induction on the script. -/
@[simp] theorem map_fst_bindValues {α : Type} (script : List α) (values : List (List Value)) :
    (bindValues script values).map (·.1) = script := by
  induction script generalizing values with
  | nil => rfl
  | cons statement rest ih => simp [bindValues, ih]

/-! The lemmas with which a proof computes a script (ADR 0013, D8): one statement at a
time ({lit}`runSqlFrom_cons`, {lit}`advance_effect`), the effects of the statements that
succeed ({lit}`effect_createTable_ok`, {lit}`effect_addColumn_ok`, {lit}`effect_write_ok`),
and {lit}`SqlState.publish_ok` for the next state. A proof that uses them does not unfold
{lit}`runSql`, {lit}`runSqlFrom`, {lit}`advance`, {lit}`literalStep` or {lit}`step`. The
frame lemmas of the database, for example {lit}`Database.table_setRows_other` (a write
to position {lit}`k` leaves every other position as it was), are in
{lit}`Catalog.TableMutationLaws.lean`. -/

/-- For every position and state, the run of no statement finishes the state with its
database ({name}`SqlState.finish`). Proof sketch: the definition. -/
@[simp] theorem runSqlFrom_nil (position : Nat) (state : SqlState) :
    runSqlFrom position [] state = state.finish (.success state.database) := by rfl

/-- For every position, statement, list of values, rest of the script and state, the run
advances the first statement with the values ({name}`advance`): a halt is the outcome, and a
next state runs the rest from the next position. Proof sketch: the definition. -/
theorem runSqlFrom_cons (position : Nat) (statement : Resolved.Statement) (parameters : List Value)
    (rest : List (Resolved.Statement × List Value)) (state : SqlState) :
    runSqlFrom position ((statement, parameters) :: rest) state = match advance position statement parameters state with
      | .halt outcome => outcome
      | .next next => runSqlFrom (position + 1) rest next := by rfl

/-- For every position, list of values, state and statement that is not transaction control
({name}`Resolved.Statement.isControl`), {name}`advance` publishes the statement's effect
({name}`literalStep`) at the clock value of the position ({name}`SqlState.publish`), and
then applies the counts of the statement's run ({name}`SqlTransition.counted`). Proof
sketch: case analysis on the statement; transaction control contradicts the premise, and
every other arm of {name}`advance` is this publication. -/
theorem advance_effect (position : Nat) (statement : Resolved.Statement) (parameters : List Value) (state : SqlState)
    (ordinary : statement.isControl = false) :
    advance position statement parameters state =
      (state.publish position ((state.statementRun (state.clock position) parameters statement).effect)).counted
        (state.statementRun (state.clock position) parameters statement).counts := by
  obtain ⟨begins, commits, rollsBack⟩ := Resolved.Statement.control_flags
  cases statement <;> first | rfl | simp_all

/-- For every position, list of values, state and CREATE TABLE, {name}`advance` publishes its effect
({name}`advance_effect` for this form, which {lit}`simp` can use without a side goal). Proof sketch: the definition. -/
@[simp] theorem advance_createTable (step : Nat) (parameters : List Value) (state : SqlState) (target : Nat) (name : Identifier) (table : CatalogTable) :
    advance step (.createTable target name table) parameters state = state.publish step ((state.statementRun (state.clock step) parameters (.createTable target name table)).effect) := by
  simp [advance, advanceRun, advanceWith, SqlState.statementRun, runStatement]

/-- For every position, list of values, state and CREATE INDEX, {name}`advance` publishes its effect
({name}`advance_effect` for this form, which {lit}`simp` can use without a side goal). Proof sketch: the definition. -/
@[simp] theorem advance_createIndex (step : Nat) (parameters : List Value) (state : SqlState) (target : Nat) (name : Identifier) (index : CatalogIndex) :
    advance step (.createIndex target name index) parameters state = state.publish step ((state.statementRun (state.clock step) parameters (.createIndex target name index)).effect) := by
  simp [advance, advanceRun, advanceWith, SqlState.statementRun, runStatement]

/-- For every position, list of values, state and ADD COLUMN, {name}`advance` publishes its effect
({name}`advance_effect` for this form, which {lit}`simp` can use without a side goal). Proof sketch: the definition.
It holds for either value of the flag {lit}`refuses`: a refused addition keeps the database. -/
@[simp] theorem advance_addColumn (step : Nat) (parameters : List Value) (state : SqlState) (target : Nat) (column : CatalogColumn) (refuses : Bool) :
    advance step (.addColumn target column refuses) parameters state = state.publish step ((state.statementRun (state.clock step) parameters (.addColumn target column refuses)).effect) := by
  simp [advance, advanceRun, advanceWith, SqlState.statementRun, runStatement]

/-- For every position, list of values, state and INSERT with any subqueries, {name}`advance` publishes its effect and applies its counts
({name}`advance_effect` for this form, which {lit}`simp` can use without a side goal). Proof sketch: the definition. -/
@[simp] theorem advance_insert (step : Nat) (parameters : List Value) (state : SqlState) (target : Nat) (rows : List (List Resolved.Cell)) (returning : List (Resolved.Expr × String))
    (subqueries : List Resolved.Query) :
    advance step (.insert target rows returning subqueries) parameters state =
      (state.publish step ((state.statementRun (state.clock step) parameters (.insert target rows returning subqueries)).effect)).counted
        (state.statementRun (state.clock step) parameters (.insert target rows returning subqueries)).counts := by rfl

/-- For every position, list of values, state and INSERT with clauses or an algorithm and any subqueries, {name}`advance` publishes its effect and applies its counts
({name}`advance_effect` for this form, which {lit}`simp` can use without a side goal). Proof sketch: the definition. -/
@[simp] theorem advance_upsert (step : Nat) (parameters : List Value) (state : SqlState) (target : Nat) (rows : List (List Resolved.Cell)) (clauses : List Resolved.ConflictClause)
    (returning : List (Resolved.Expr × String)) (algorithm : Option ConflictAlgorithm) (subqueries : List Resolved.Query) :
    advance step (.upsert target rows clauses returning algorithm subqueries) parameters state =
      (state.publish step ((state.statementRun (state.clock step) parameters (.upsert target rows clauses returning algorithm subqueries)).effect)).counted
        (state.statementRun (state.clock step) parameters (.upsert target rows clauses returning algorithm subqueries)).counts := by
  rfl

/-- For every position, list of values, state and UPDATE with any subqueries, {name}`advance` publishes its effect and applies its counts
({name}`advance_effect` for this form, which {lit}`simp` can use without a side goal). Proof sketch: the definition. -/
@[simp] theorem advance_update (step : Nat) (parameters : List Value) (state : SqlState) (target : Nat) (assignments : List (Nat × Resolved.Expr)) (filter : Option Resolved.Expr)
    (returning : List (Resolved.Expr × String)) (subqueries : List Resolved.Query) :
    advance step (.update target assignments filter returning subqueries) parameters state =
      (state.publish step ((state.statementRun (state.clock step) parameters (.update target assignments filter returning subqueries)).effect)).counted
        (state.statementRun (state.clock step) parameters (.update target assignments filter returning subqueries)).counts := by rfl

/-- For every position, list of values, state and DELETE with any subqueries, {name}`advance` publishes its effect and applies its counts
({name}`advance_effect` for this form, which {lit}`simp` can use without a side goal). Proof sketch: the definition. -/
@[simp] theorem advance_delete (step : Nat) (parameters : List Value) (state : SqlState) (target : Nat) (filter : Option Resolved.Expr) (returning : List (Resolved.Expr × String))
    (subqueries : List Resolved.Query) :
    advance step (.delete target filter returning subqueries) parameters state =
      (state.publish step ((state.statementRun (state.clock step) parameters (.delete target filter returning subqueries)).effect)).counted
        (state.statementRun (state.clock step) parameters (.delete target filter returning subqueries)).counts := by rfl

/-- For every position, list of values, state, query and list of subqueries, {name}`advance` publishes its effect
({name}`advance_effect` for this form, which {lit}`simp` can use without a side goal). Proof sketch: the definition. -/
@[simp] theorem advance_query (step : Nat) (parameters : List Value) (state : SqlState) (query : Resolved.Query)
    (subqueries : List Resolved.Query) :
    advance step (.query query subqueries) parameters state =
      state.publish step ((state.statementRun (state.clock step) parameters (.query query subqueries)).effect) := by
  simp [advance, advanceRun, advanceWith, SqlState.statementRun, runStatement]

/-- For every position, list of values, state and a statement that SQLite refuses, {name}`advance` publishes its effect
({name}`advance_effect` for this form, which {lit}`simp` can use without a side goal). Proof sketch: the definition. -/
@[simp] theorem advance_prepareError (step : Nat) (parameters : List Value) (state : SqlState) (error : PrepareError) :
    advance step (.prepareError error) parameters state = state.publish step ((state.statementRun (state.clock step) parameters (.prepareError error)).effect) := by
  simp [advance, advanceRun, advanceWith, SqlState.statementRun, runStatement]

/-- For every state, position and database, publishing an effect that succeeds with the
database continues with the state that has that database. Proof sketch: the definition. -/
@[simp] theorem SqlState.publish_ok (state : SqlState) (position : Nat) (database : Database) :
    state.publish position (.ok database) = .next { state with database } := by rfl

/-- For every idle database, position, reason other than FAIL and reached database,
publishing an effect that fails halts with the failure at the position over the idle
database: an idle state keeps its database for every error but FAIL. Proof sketch: the
FAIL test fails, and {name}`SqlState.failed_idle` gives the plain failure. -/
theorem SqlState.publish_error_idle (database : Database) (position : Nat) (reason : ExecutionError)
    (reached : Database) (notFail : reason ≠ .constraintFail) :
    ({ database := database } : SqlState).publish position (.error (reason, reached)) =
      .halt (.failure position reason database) := by
  simp [SqlState.publish, notFail, SqlState.failed_idle]

/-- For every idle database, position, prepare error and reached database, publishing
the prepare error halts with the failure at the position over the idle database
({name}`SqlState.publish_error_idle` for this error, which {lit}`simp` can use without a
side goal). Proof sketch: {name}`SqlState.publish_error_idle`; a prepare error is not
FAIL. -/
@[simp] theorem SqlState.publish_prepare_idle (database : Database) (position : Nat) (error : PrepareError)
    (reached : Database) :
    ({ database := database } : SqlState).publish position (.error (.prepare error, reached)) =
      .halt (.failure position (.prepare error) database) :=
  SqlState.publish_error_idle database position _ reached (by simp)

/-- For every clock value, counters, list of values, database and prepare error, the effect of the statement that
SQLite refuses to prepare is that error over the database. Proof sketch: the definition
of {name}`step`. -/
@[simp] theorem effect_prepareError (clock : Int) (counters : Counters) (parameters : List Value) (database : Database) (error : PrepareError) :
    literalStep clock counters parameters (.prepareError error) database = .error (.prepare error, database) := by rfl

end Belay.Sqlite.Model
