module

public import Belay.Sqlite.Model.Execution.Dispatch.ConnectionStep
public import Belay.Sqlite.Model.Execution.Dispatch.ScriptRun
public import Belay.Sqlite.Model.Execution.State.Output
public import Belay.Sqlite.Model.Mutation.Ddl.DerivedColumnTableLaws
public import Belay.Sqlite.Model.Mutation.Exec -- shake: keep
public import Belay.Sqlite.Model.Query.Exec -- shake: keep
import Belay.Sqlite.Model.Catalog.TableMutationLaws
import Belay.Sqlite.Model.Execution.StepRuleAttr
import Belay.Sqlite.Model.Resolution.Write.BackfillLaws
import Belay.Sqlite.Model.Values.Core.ValueLaws
import all Belay.Sqlite.Model.Execution.Dispatch.ConnectionStep
import all Belay.Sqlite.Model.Execution.Dispatch.InsertSelectAlternativesLaws
import all Belay.Sqlite.Model.Execution.Dispatch.OutputSemantics
import all Belay.Sqlite.Model.Execution.Dispatch.ScriptExecution
import all Belay.Sqlite.Model.Execution.Dispatch.ScriptRun
import all Belay.Sqlite.Model.Execution.Dispatch.StepSemantics
import all Belay.Sqlite.Model.Execution.Dispatch.SuccessfulScriptEffectsLaws
import all Belay.Sqlite.Model.Execution.Frame.ConnectionStateLaws
import all Belay.Sqlite.Model.Execution.State.Connection
import all Belay.Sqlite.Model.Execution.State.Output
import all Belay.Sqlite.Model.Execution.State.SqlState

public section

set_option doc.verso true

/-! The exact kind rule of CREATE TABLE. The rule {lit}`runScriptStep_createTable_eq` applies to a statement that
resolves to {lit}`Resolved.Statement.createTable`. A case split on the condition of its equation gives each fact
about the step: the output, the next connection and the absence of a further execution. A CREATE
TABLE text can also resolve to a prepare error (a name in use) or to a no-op ({lit}`IF NOT EXISTS`). The resolved constructor selects the rule in each case. -/

namespace Belay.Sqlite.Model

/-- The kind rule of CREATE TABLE. For every resolution context, clock, index, connection, statement, parameter
values, resolution state, target position, name and table definition: if the statement resolves from the
connection to CREATE TABLE of the table with the name at the target position, the step of the statement is
exactly this:
* When the target position is the length of the catalog of the database and the database has one row list for
  each catalog object, the step continues with output {lean}`Output.done 0`, with the connection whose database
  includes the new table and the sequence table if needed ({name}`Database.createTableWithSequence`)
  and with nothing else changed
  ({name}`Connection.withDatabase`), and with no further execution.
* Otherwise the run ends with the reason {name}`unmodeledHere`.
The rule has no premise about the clock, the counters or the settings: CREATE TABLE reads neither the clock nor a
counter, counts nothing, and keeps the settings. A valid database satisfies the second condition, and the resolver
gives the end of the catalog as the target. Proof sketch: unfold the step with the resolution; the effect is
{name}`step` of CREATE TABLE, which succeeds exactly under the two conditions and else fails as unmodeled; the
counts are the default ({name}`Counters.apply_default`), and the resolution certificate keeps the settings. -/
@[step_rule] theorem runScriptStep_createTable_eq {context : ResolveContext} {clock : Option Clock} {index : Nat}
    {connection : Connection} {statement : Syntax.Statement} {parameters : List Value} {after : ResolveState}
    {target : Nat} {name : Identifier} {table : CatalogTable}
    (found : resolveStatement context connection.resolveState statement = .ok (.createTable target name table, after)) :
    runScriptStep context clock index connection statement parameters =
      if target = connection.state.database.catalog.length ∧
          connection.state.database.rows.length = connection.state.database.catalog.length then
        .continued (.done 0) (connection.withDatabase (connection.state.database.createTableWithSequence name table)) []
      else .ended unmodeledHere := by
  have ordinary : (Resolved.Statement.createTable target name table).isControl = false := by
    rw [Resolved.Statement.isControl_eq]
  have same := (resolveStatement_certificate context connection.resolveState after statement _ found).after
  rw [ResolveState.after_of_isControl connection.resolveState ordinary] at same
  have reads : (Resolved.Statement.createTable target name table).clockExpressions = [] :=
    Resolved.Statement.clockExpressions_createTable _ _ _
  have quiet : (Resolved.Statement.createTable target name table).readsClock = false := by
    simp [Resolved.Statement.readsClock, reads]
  have noCounters : (Resolved.Statement.createTable target name table).counterReads = [] := by
    apply Resolved.Statement.counterReads_nil
    simp [reads]
  simp only [runScriptStep, runScriptStepWith, found, ranScriptStep, statementClock, quiet,
    noCounters,
    advanceRun_ordinary index _ connection.state _ ordinary, SqlState.statementRun, runStatement, Model.step]
  by_cases guard : target = connection.state.database.catalog.length ∧
      connection.state.database.rows.length = connection.state.database.catalog.length
  · simp only [Bool.false_eq_true, ite_true, ite_false, Counters.firstUnknown_nil, Option.isNone_none, Bool.and_self,
    Bool.not_true, Output.ofStep, haltError, SqlTransition.counted, SqlState.publish, guard, BEq.rfl,
    Counters.apply_default, statementOutput, Resolved.Statement.returnsRows, Option.getD_none, RunStep.withOthers,
    StatementExecution.ofAlternatives, same, Connection.resolveState, List.mapM_nil, Connection.afterStep,
    Connection.withDatabase]
    rfl
  · simp only [Bool.false_eq_true, ite_false, Counters.firstUnknown_nil, Option.isNone_none, Bool.and_self,
    Bool.not_true, Output.ofStep, SqlTransition.counted, SqlState.publish, Bool.and_eq_true, beq_iff_eq, guard,
    reduceCtorEq, haltError_failed]

/-! Exact steps for resolved schema statements. Each equation gives every ending reason, output
and next connection from the resolution of a single statement. -/

/-- The database after appending a view, with empty storage at its new catalog position. -/
def Database.appendView (database : Database) (name : Identifier) (view : CatalogView) : Database :=
  { catalog := database.catalog.createView name view, rows := database.rows ++ [[]] }

/-- The database after appending an index, with empty storage at its new catalog position. -/
def Database.appendIndex (database : Database) (name : Identifier) (idx : CatalogIndex) : Database :=
  { catalog := database.catalog.createIndex name idx, rows := database.rows ++ [[]] }

/-- For every resolution context, clock, index, connection and parameter list, if the statement resolves
to the specified createView operation, the following equation gives its step.
Creation at the end of an aligned catalog reports zero changes and appends the view with empty storage.
Otherwise the step ends as unmodeled.
There are no further executions. Proof sketch: specialize the step to the resolution and reduce
the table, transition and output checks for each branch. -/
@[step_rule] theorem runScriptStep_createView_eq {context : ResolveContext} {clock : Option Clock} {index : Nat}
    {connection : Connection} {statement : Syntax.Statement} {parameters : List Value} {after : ResolveState}
    {pos : Nat} {name : Identifier} {view : CatalogView} (found : resolveStatement context connection.resolveState statement =
      .ok (.createView pos name view, after)) :
    runScriptStep context clock index connection statement parameters =
      let db := connection.state.database
      if pos = db.catalog.length ∧ db.rows.length = db.catalog.length then
        .continued (.done 0) (connection.withDatabase (db.appendView name view)) []
      else .ended unmodeledHere := by
  have ordinary : (Resolved.Statement.createView pos name view).isControl = false := by simp [Resolved.Statement.isControl_eq]
  have same := (resolveStatement_certificate context connection.resolveState after statement _ found).after
  rw [ResolveState.after_of_isControl connection.resolveState ordinary] at same
  simp only [runScriptStep, runScriptStepWith, found]
  have quiet : (Resolved.Statement.createView pos name view).readsClock = false := by
    simp [Resolved.Statement.readsClock, Resolved.Statement.clockExpressions_createView]
  have reads : (Resolved.Statement.createView pos name view).counterReads = [] := by
    apply Resolved.Statement.counterReads_nil
    simp [Resolved.Statement.clockExpressions_createView]
  simp only [statementClock, quiet, reads, Bool.false_eq_true, ite_false, Counters.firstUnknown_nil,
    SqlState.statementRun, runStatement, Model.step, advanceRun_ordinary index _ connection.state _ ordinary]
  by_cases aligned : pos = connection.state.database.catalog.length ∧ connection.state.database.rows.length = connection.state.database.catalog.length
  · simp only [Bool.and_eq_true, beq_iff_eq, aligned]
    simp [ranScriptStep, SqlTransition.counted, SqlState.publish, Output.ofStep,
      statementOutput, Resolved.Statement.returnsRows, StatementExecution.ofAlternatives, RunStep.withOthers,
      Connection.afterStep, Connection.withDatabase,
      same, Connection.resolveState, Database.appendView] <;> first | rfl | (simp [haltError]; rfl)
  · simp [aligned, ranScriptStep, SqlTransition.counted, SqlState.publish, Output.ofStep, haltError_failed]

/-- For every resolution context, clock, index, connection and parameter list, if the statement resolves
to the specified createTrigger operation, the following equation gives its step.
Creation at the end of an aligned catalog reports zero changes and appends the trigger with empty storage.
Otherwise the step ends as unmodeled.
There are no further executions. Proof sketch: specialize the step to the resolution and reduce
the table, transition and output checks for each branch. -/
@[step_rule] theorem runScriptStep_createTrigger_eq {context : ResolveContext} {clock : Option Clock} {index : Nat}
    {connection : Connection} {statement : Syntax.Statement} {parameters : List Value} {after : ResolveState}
    {pos : Nat} {name : Identifier} {trigger : CatalogTrigger} (found : resolveStatement context connection.resolveState statement =
      .ok (.createTrigger pos name trigger, after)) :
    runScriptStep context clock index connection statement parameters =
      let db := connection.state.database
      if pos = db.catalog.length ∧ db.rows.length = db.catalog.length then
        .continued (.done 0) (connection.withDatabase (db.appendTrigger name trigger)) []
      else .ended unmodeledHere := by
  have ordinary : (Resolved.Statement.createTrigger pos name trigger).isControl = false := by simp [Resolved.Statement.isControl_eq]
  have same := (resolveStatement_certificate context connection.resolveState after statement _ found).after
  rw [ResolveState.after_of_isControl connection.resolveState ordinary] at same
  simp only [runScriptStep, runScriptStepWith, found]
  have quiet : (Resolved.Statement.createTrigger pos name trigger).readsClock = false := by
    simp [Resolved.Statement.readsClock, Resolved.Statement.clockExpressions_createTrigger]
  have reads : (Resolved.Statement.createTrigger pos name trigger).counterReads = [] := by
    apply Resolved.Statement.counterReads_nil
    simp [Resolved.Statement.clockExpressions_createTrigger]
  simp only [statementClock, quiet, reads, Bool.false_eq_true, ite_false, Counters.firstUnknown_nil,
    SqlState.statementRun, runStatement, Model.step, advanceRun_ordinary index _ connection.state _ ordinary]
  by_cases aligned : pos = connection.state.database.catalog.length ∧ connection.state.database.rows.length = connection.state.database.catalog.length
  · simp only [Bool.and_eq_true, beq_iff_eq, aligned]
    simp [ranScriptStep, SqlTransition.counted, SqlState.publish, Output.ofStep,
      statementOutput, Resolved.Statement.returnsRows, StatementExecution.ofAlternatives, RunStep.withOthers,
      Connection.afterStep, Connection.withDatabase,
      same, Connection.resolveState, Database.appendTrigger_eq] <;> first | rfl | (simp [haltError]; rfl)
  · simp [aligned, ranScriptStep, SqlTransition.counted, SqlState.publish, Output.ofStep, haltError_failed]

/-- For every resolution context, clock, index, connection and parameter list, if the statement resolves
to the specified createIndex operation, the following equation gives its step.
An unaligned catalog, a position other than its end, or a missing indexed table ends the run.
A unique index on repeated key values reports a constraint error and keeps the connection. Otherwise the
step reports zero changes and appends the index with empty storage.
There are no further executions. Proof sketch: specialize the step to the resolution and reduce
the table, transition and output checks for each branch. -/
@[step_rule] theorem runScriptStep_createIndex_eq {context : ResolveContext} {clock : Option Clock} {index : Nat}
    {connection : Connection} {statement : Syntax.Statement} {parameters : List Value} {after : ResolveState}
    {pos : Nat} {name : Identifier} {idx : CatalogIndex} (found : resolveStatement context connection.resolveState statement =
      .ok (.createIndex pos name idx, after)) :
    runScriptStep context clock index connection statement parameters =
      let db := connection.state.database
      if pos = db.catalog.length ∧ db.rows.length = db.catalog.length then
        match db.table idx.table with
        | none => .ended unmodeledHere
        | some table =>
          if idx.unique && !LiteralData.uniqueRows idx.uniqueKey table.rows then
            .continued (.error ExecutionError.constraintViolation.primaryCode) connection []
          else .continued (.done 0) (connection.withDatabase (db.appendIndex name idx)) []
      else .ended unmodeledHere := by
  have ordinary : (Resolved.Statement.createIndex pos name idx).isControl = false := by simp [Resolved.Statement.isControl_eq]
  have same := (resolveStatement_certificate context connection.resolveState after statement _ found).after
  rw [ResolveState.after_of_isControl connection.resolveState ordinary] at same
  simp only [runScriptStep, runScriptStepWith, found]
  have quiet : (Resolved.Statement.createIndex pos name idx).readsClock = false := by
    simp [Resolved.Statement.readsClock, Resolved.Statement.clockExpressions_createIndex]
  have reads : (Resolved.Statement.createIndex pos name idx).counterReads = [] := by
    apply Resolved.Statement.counterReads_nil
    simp [Resolved.Statement.clockExpressions_createIndex]
  simp only [statementClock, quiet, reads, Bool.false_eq_true, ite_false, Counters.firstUnknown_nil,
    SqlState.statementRun, runStatement, Model.step, advanceRun_ordinary index _ connection.state _ ordinary]
  by_cases aligned : pos = connection.state.database.catalog.length ∧ connection.state.database.rows.length = connection.state.database.catalog.length
  · simp only [Bool.and_eq_true, beq_iff_eq, aligned]
    cases located : connection.state.database.table idx.table with
    | none => simp [ranScriptStep, SqlTransition.counted, SqlState.publish, Output.ofStep, haltError_failed]
    | some table =>
      by_cases collision : idx.unique = true ∧ LiteralData.uniqueRows idx.uniqueKey table.rows = false <;>
        simp [collision, ranScriptStep, SqlTransition.counted, SqlState.publish, Output.ofStep, haltError_failed,
      statementOutput, Resolved.Statement.returnsRows, StatementExecution.ofAlternatives, RunStep.withOthers,
      Connection.afterStep, Connection.afterError_failed, Connection.afterWrite, Connection.withDatabase,
      same, Connection.resolveState, Database.appendIndex] <;> first | rfl | (simp [haltError]; rfl)
  · simp [aligned, ranScriptStep, SqlTransition.counted, SqlState.publish, Output.ofStep, haltError_failed]

end Belay.Sqlite.Model
