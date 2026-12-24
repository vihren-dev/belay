module

public import Belay.Sqlite.Model.Execution.Dispatch.ConnectionStep
public import Belay.Sqlite.Model.Execution.Dispatch.ScriptRun
public import Belay.Sqlite.Model.Execution.State.Output
public import Belay.Sqlite.Model.Mutation.Exec -- shake: keep
public import Belay.Sqlite.Model.Query.Exec -- shake: keep
import Belay.Sqlite.Model.Resolution.Ddl.SchemaObjectLaws
import Belay.Sqlite.Model.Resolution.Ddl.StatementArmsLaws
import all Belay.Sqlite.Model.Execution.Dispatch.ConnectionStep
import all Belay.Sqlite.Model.Execution.Dispatch.CreateObjectLaws
import all Belay.Sqlite.Model.Execution.Dispatch.InsertSelectAlternativesLaws
import all Belay.Sqlite.Model.Execution.Dispatch.OutputSemantics
import all Belay.Sqlite.Model.Execution.Dispatch.ScriptExecution
import all Belay.Sqlite.Model.Execution.Dispatch.ScriptRun
import all Belay.Sqlite.Model.Execution.Dispatch.ScriptStructureLaws
import all Belay.Sqlite.Model.Execution.Dispatch.StepSemantics
import all Belay.Sqlite.Model.Execution.Dispatch.SuccessfulScriptEffectsLaws
import all Belay.Sqlite.Model.Execution.Dispatch.WriteExecution
import all Belay.Sqlite.Model.Execution.Frame.ConnectionStateLaws
import all Belay.Sqlite.Model.Execution.State.Connection
import all Belay.Sqlite.Model.Execution.State.Output
import all Belay.Sqlite.Model.Execution.State.SqlState

public section

set_option doc.verso true

/-! Exact steps for resolved schema statements. Each equation gives every ending reason, output
and next connection from the resolution of a single statement. -/

namespace Belay.Sqlite.Model

/-- For every resolution context, clock, index, connection and parameter list, if the statement resolves
to the specified dropPlain operation, the following equation gives its step.
DROP without write rules removes the listed positions, their rows and the matching sequence
entries for automatic keys. It reports zero changes
and keeps the snapshot, settings and counters.
There are no further executions. Proof sketch: specialize the step to the resolution and reduce
the table, transition and output checks for each branch. -/
@[step_rule] theorem runScriptStep_dropPlain_eq {context : ResolveContext} {clock : Option Clock} {index : Nat}
    {connection : Connection} {statement : Syntax.Statement} {parameters : List Value} {after : ResolveState}
    {positions : List Nat} (found : resolveStatement context connection.resolveState statement =
      .ok (.drop positions none, after)) :
    runScriptStep context clock index connection statement parameters =
      let db := connection.state.database
      .continued (.done 0) (connection.withDatabase (db.dropWithSequence positions)) [] := by
  have ordinary : (Resolved.Statement.drop positions none).isControl = false := by simp [Resolved.Statement.isControl_eq]
  have same := (resolveStatement_certificate context connection.resolveState after statement _ found).after
  rw [ResolveState.after_of_isControl connection.resolveState ordinary] at same
  simp only [runScriptStep, runScriptStepWith, found]
  have quiet : (Resolved.Statement.drop positions none).readsClock = false := by
    simp [Resolved.Statement.readsClock, Resolved.Statement.clockExpressions_drop]
  have reads : (Resolved.Statement.drop positions none).counterReads = [] := by
    apply Resolved.Statement.counterReads_nil
    simp [Resolved.Statement.clockExpressions_drop]
  simp only [statementClock, quiet, reads, Bool.false_eq_true, ite_false, Counters.firstUnknown_nil,
    SqlState.statementRun, runStatement, Model.step, advanceRun_ordinary index _ connection.state _ ordinary]
  simp [ranScriptStep, SqlTransition.counted, SqlState.publish, Output.ofStep,
      statementOutput, Resolved.Statement.returnsRows, StatementExecution.ofAlternatives, RunStep.withOthers,
      Connection.afterStep, Connection.withDatabase,
      StatementRun.withKeys, same, Connection.resolveState] <;> first | rfl | (simp [haltError]; rfl)

/-- For every resolution context, clock, index, connection and parameter list, if the statement resolves
to the specified rewrite operation, the following equation gives its step.
When the stored and renamed catalogs have the same outline, the step installs the renamed catalog,
updates the affected sequence names and reports zero changes. Otherwise the step ends as unmodeled.
There are no further executions. Proof sketch: specialize the step to the resolution and reduce
the table, transition and output checks for each branch. -/
@[step_rule] theorem runScriptStep_rewrite_eq {context : ResolveContext} {clock : Option Clock} {index : Nat}
    {connection : Connection} {statement : Syntax.Statement} {parameters : List Value} {after : ResolveState}
    {renamed : Catalog} (found : resolveStatement context connection.resolveState statement =
      .ok (.rewrite renamed, after)) :
    runScriptStep context clock index connection statement parameters =
      let db := connection.state.database
      if db.catalog.sameOutline renamed then
        .continued (.done 0) (connection.withDatabase (db.renameWithSequence renamed)) []
      else .ended unmodeledHere := by
  have ordinary : (Resolved.Statement.rewrite renamed).isControl = false := by simp [Resolved.Statement.isControl_eq]
  have same := (resolveStatement_certificate context connection.resolveState after statement _ found).after
  rw [ResolveState.after_of_isControl connection.resolveState ordinary] at same
  simp only [runScriptStep, runScriptStepWith, found]
  have quiet : (Resolved.Statement.rewrite renamed).readsClock = false := by
    simp [Resolved.Statement.readsClock, Resolved.Statement.clockExpressions_rewrite]
  have reads : (Resolved.Statement.rewrite renamed).counterReads = [] := by
    apply Resolved.Statement.counterReads_nil
    simp [Resolved.Statement.clockExpressions_rewrite]
  simp only [statementClock, quiet, reads, Bool.false_eq_true, ite_false, Counters.firstUnknown_nil,
    SqlState.statementRun, runStatement, Model.step, advanceRun_ordinary index _ connection.state _ ordinary]
  cases guard : connection.state.database.catalog.sameOutline renamed <;>
    simp [ranScriptStep, SqlTransition.counted, SqlState.publish, Output.ofStep, haltError_failed,
      statementOutput, Resolved.Statement.returnsRows, StatementExecution.ofAlternatives, RunStep.withOthers,
      Connection.afterStep, Connection.withDatabase,
      same, Connection.resolveState] <;> first | rfl | (simp [haltError]; rfl)

/-- For every resolution context, clock, index, connection and parameter list, if the statement resolves
to the specified dropColumn operation, the following equation gives its step.
When the drop-column guard passes, the step drops the column from its stored rows, installs the
resolved catalog and reports zero changes. Otherwise the step ends as unmodeled.
There are no further executions. Proof sketch: specialize the step to the resolution and reduce
the table, transition and output checks for each branch. -/
@[step_rule] theorem runScriptStep_dropColumn_eq {context : ResolveContext} {clock : Option Clock} {index : Nat}
    {connection : Connection} {statement : Syntax.Statement} {parameters : List Value} {after : ResolveState}
    {target col : Nat} {stored : Catalog} (found : resolveStatement context connection.resolveState statement =
      .ok (.dropColumn target col stored, after)) :
    runScriptStep context clock index connection statement parameters =
      let db := connection.state.database
      if db.runsDropColumn target col stored then
        .continued (.done 0) (connection.withDatabase (db.dropColumn target col stored)) []
      else .ended unmodeledHere := by
  have ordinary : (Resolved.Statement.dropColumn target col stored).isControl = false := by simp [Resolved.Statement.isControl_eq]
  have same := (resolveStatement_certificate context connection.resolveState after statement _ found).after
  rw [ResolveState.after_of_isControl connection.resolveState ordinary] at same
  simp only [runScriptStep, runScriptStepWith, found]
  have quiet : (Resolved.Statement.dropColumn target col stored).readsClock = false := by
    simp [Resolved.Statement.readsClock, Resolved.Statement.clockExpressions_dropColumn]
  have reads : (Resolved.Statement.dropColumn target col stored).counterReads = [] := by
    apply Resolved.Statement.counterReads_nil
    simp [Resolved.Statement.clockExpressions_dropColumn]
  simp only [statementClock, quiet, reads, Bool.false_eq_true, ite_false, Counters.firstUnknown_nil,
    SqlState.statementRun, runStatement, Model.step, advanceRun_ordinary index _ connection.state _ ordinary]
  cases guard : connection.state.database.runsDropColumn target col stored <;>
    simp [ranScriptStep, SqlTransition.counted, SqlState.publish, Output.ofStep, haltError_failed,
      statementOutput, Resolved.Statement.returnsRows, StatementExecution.ofAlternatives, RunStep.withOthers,
      Connection.afterStep, Connection.withDatabase,
      same, Connection.resolveState] <;> first | rfl | (simp [haltError]; rfl)

/-- For every resolution context, clock, index, connection and parameter list, if the statement resolves
to the specified prepareError operation, the following equation gives its step.
A resolved preparation refusal reports its primary error code and keeps the entire connection.
There are no further executions. Proof sketch: specialize the step to the resolution and reduce
the table, transition and output checks for each branch. -/
@[step_rule] theorem runScriptStep_prepareError_eq {context : ResolveContext} {clock : Option Clock} {index : Nat}
    {connection : Connection} {statement : Syntax.Statement} {parameters : List Value} {after : ResolveState}
    {reason : PrepareError} (found : resolveStatement context connection.resolveState statement =
      .ok (.prepareError reason, after)) :
    runScriptStep context clock index connection statement parameters =
      .continued (.error (ExecutionError.prepare reason).primaryCode) connection [] := by
  have ordinary : (Resolved.Statement.prepareError reason).isControl = false := by simp [Resolved.Statement.isControl_eq]
  have same := (resolveStatement_certificate context connection.resolveState after statement _ found).after
  rw [ResolveState.after_of_isControl connection.resolveState ordinary] at same
  simp only [runScriptStep, runScriptStepWith, found]
  have quiet : (Resolved.Statement.prepareError reason).readsClock = false := by
    simp [Resolved.Statement.readsClock, Resolved.Statement.clockExpressions_prepareError]
  have reads : (Resolved.Statement.prepareError reason).counterReads = [] := by
    apply Resolved.Statement.counterReads_nil
    simp [Resolved.Statement.clockExpressions_prepareError]
  simp only [statementClock, quiet, reads, Bool.false_eq_true, ite_false, Counters.firstUnknown_nil,
    SqlState.statementRun, runStatement, Model.step, advanceRun_ordinary index _ connection.state _ ordinary]
  simp [ranScriptStep, SqlTransition.counted, SqlState.publish, Output.ofStep, haltError_failed,
      StatementExecution.ofAlternatives, RunStep.withOthers,
      Connection.afterStep, Connection.afterError_failed, Connection.afterWrite,
      same, Connection.resolveState] <;> first | rfl | (simp [haltError]; rfl)

/-! CREATE TRIGGER as one step of a script (ADR 0017, S6). Registering a trigger changes the catalog
and the storage slots and nothing else: no trigger body runs. The module gives the connection that a
successful step reaches. -/

/-- For every connection, trigger name, trigger and error-free step of CREATE TRIGGER without IF NOT
EXISTS that continues: the next connection is the connection with the catalog that holds the trigger, an
empty storage slot appended, and some counters. In plain words, the rows of every table stay, and the
trigger may have any written body, because registration does not execute it. Clock, snapshot and both
settings stay. Proof sketch: success excludes preparation errors and the failure of the storage
alignment, leaving the single append effect. -/
theorem createTrigger_step {context : ResolveContext} {clock : Option Clock} {index : Nat}
    {connection next : Connection} {parameters : List Value} {output : Output} {others : List StatementExecution}
    (name : Identifier) (trigger : CatalogTrigger)
    (step : runScriptStep context clock index connection
      (.createTrigger name false trigger.time trigger.event trigger.table trigger.condition trigger.body
        none (if trigger.temporary then some Schemas.tempName else none) trigger.targetSchema)
      parameters = .continued output next others)
    (noError : output.isError = false) :
    ∃ counters, next = { connection with state := { connection.state with
      database := { catalog := connection.state.database.catalog.createTrigger name trigger,
                    rows := connection.state.database.rows ++ [[]] },
      counters } } := by
  obtain ⟨resolved, after, _, resolution, _⟩ := runScriptStep_ran step
  obtain ⟨persistent, localTarget⟩ := resolveStatement_trigger_local (trigger := trigger) resolution
  simp only [persistent, Bool.false_eq_true, ↓reduceIte, localTarget] at resolution step
  have body := resolution
  simp only [resolveStatement_createTrigger, ResolveState.withCatalog_eq, Except.map] at body
  split at body
  · cases body
  · rename_i pair bodyOk
    obtain ⟨resolvedBody, catalog⟩ := pair
    cases body
    rcases createTrigger_resolution_cases bodyOk with ⟨error, rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [runScriptStep_prepareError_eq resolution] at step
      cases step
      cases noError
    · rw [runScriptStep_createTrigger_eq resolution] at step
      dsimp only at step
      split at step
      · cases step
        rw [Database.appendTrigger_eq]
        cases trigger
        simp only at persistent localTarget
        subst_vars
        exact ⟨_, rfl⟩
      · cases step

end Belay.Sqlite.Model
