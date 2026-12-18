module

public import Belay.Sqlite.Model.Execution.Dispatch.ScriptRun
public import Belay.Sqlite.Model.Execution.State.StatementOutput
import all Belay.Sqlite.Model.Execution.Dispatch.AdvanceRun
import all Belay.Sqlite.Model.Execution.Dispatch.ConnectionStep
import all Belay.Sqlite.Model.Execution.Dispatch.CreateTableRuleLaws
import all Belay.Sqlite.Model.Execution.Dispatch.ScriptRun
import all Belay.Sqlite.Model.Execution.Dispatch.SqlAdvance
import all Belay.Sqlite.Model.Execution.Dispatch.StatementExecution
import all Belay.Sqlite.Model.Execution.Dispatch.StatementOutput
import all Belay.Sqlite.Model.Execution.Dispatch.StatementStep
import all Belay.Sqlite.Model.Execution.Dispatch.Step
import all Belay.Sqlite.Model.Execution.State.Clock
import all Belay.Sqlite.Model.Execution.State.Connection
import all Belay.Sqlite.Model.Execution.State.Outcome
import all Belay.Sqlite.Model.Execution.State.Output
import all Belay.Sqlite.Model.Execution.State.RunMessages
import all Belay.Sqlite.Model.Execution.State.SqlCounted
import all Belay.Sqlite.Model.Execution.State.SqlState
import all Belay.Sqlite.Model.Execution.State.StatementOutput
import all Belay.Sqlite.Model.Execution.State.StatementRun

public section

set_option doc.verso true

/-! Exact rules for BEGIN, COMMIT, ROLLBACK and setting pragmas. Each equation exposes the output and connection after a resolved command. -/

namespace Belay.Sqlite.Model

/-- The connection with a setting at a value: {name}`ResolveState.set` for the connection. For example, the
setting {lit}`foreign_keys` at {lean}`true` turns enforcement on and leaves the database, the transaction
and the counters as they are. -/
def Connection.set (connection : Connection) (on : Bool) : Syntax.PragmaSetting → Connection
  | .foreignKeys => { connection with foreignKeys := on }
  | .recursiveTriggers => { connection with recursiveTriggers := on }

/-- For every clock, index, connection and parameter list, if the statement resolves to this kind:
BEGIN outside a transaction reports zero changes and saves the database. Inside a transaction it
reports an active-transaction error and keeps the connection. There is one execution in each case.
Proof sketch: specialize the step to its resolution. The resolution certificate gives the settings
of the next connection. Reduce the transition and output for each case. -/
@[step_rule] theorem runScriptStep_begin_eq {context : ResolveContext} {clock : Option Clock} {index : Nat}
    {connection : Connection} {statement : Syntax.Statement} {parameters : List Value} {after : ResolveState}
    (found : resolveStatement context connection.resolveState statement = .ok (.begin, after)) :
    runScriptStep context clock index connection statement parameters =
      match connection.state.snapshot with
      | none => .continued (.done 0) { connection with state := { connection.state with snapshot := some connection.state.database } } []
      | some _ => .continued (.error ExecutionError.transactionAlreadyActive.primaryCode) connection [] := by
  have afterEq := (resolveStatement_certificate context _ _ _ _ found).after
  simp only [runScriptStep, runScriptStepWith, found]
  rw [afterEq, ResolveState.after_begin]
  simp only [statementClock, Resolved.Statement.readsClock, Resolved.Statement.clockExpressions_begin,
    List.any_nil, Bool.false_eq_true, ite_false]
  have noReads : Resolved.Statement.begin.counterReads = [] := by
    apply Resolved.Statement.counterReads_nil
    simp [Resolved.Statement.clockExpressions_begin]
  simp only [noReads, Counters.firstUnknown_nil, SqlState.statementRun, runStatement,
    Option.isNone_none, Bool.and_self, Bool.not_true, Bool.false_eq_true, ite_false]
  obtain ⟨⟨database, snapshot, clockState, counters⟩, fk, triggers⟩ := connection
  obtain ⟨changes, total, last⟩ := counters
  cases snapshot <;> cases total <;>
    simp [ranScriptStep, advanceRun, advanceWith, SqlTransition.counted, Output.ofStep,
      StatementExecution.ofAlternatives, statementOutput, Connection.afterStep, Connection.resolveState,
      RunStep.withOthers, SqlState.finish, haltError, Connection.afterError, Counters.apply_default] <;> rfl

/-- For every clock, index, connection and parameter list, if the statement resolves to this kind:
COMMIT outside a transaction reports a missing-transaction error and keeps the connection. Inside a
transaction it reports zero changes and clears the snapshot. There is one execution in each case.
Proof sketch: specialize the step to its resolution. The resolution certificate gives the settings
of the next connection. Reduce the transition and output for each case. -/
@[step_rule] theorem runScriptStep_commit_eq {context : ResolveContext} {clock : Option Clock} {index : Nat}
    {connection : Connection} {statement : Syntax.Statement} {parameters : List Value} {after : ResolveState}
    (found : resolveStatement context connection.resolveState statement = .ok (.commit, after)) :
    runScriptStep context clock index connection statement parameters =
      match connection.state.snapshot with
      | none => .continued (.error ExecutionError.noActiveTransaction.primaryCode) connection []
      | some _ => .continued (.done 0) { connection with state := { connection.state with snapshot := none } } [] := by
  have afterEq := (resolveStatement_certificate context _ _ _ _ found).after
  simp only [runScriptStep, runScriptStepWith, found]
  rw [afterEq, ResolveState.after_commit]
  simp only [statementClock, Resolved.Statement.readsClock, Resolved.Statement.clockExpressions_commit,
    List.any_nil, Bool.false_eq_true, ite_false]
  have noReads : Resolved.Statement.commit.counterReads = [] := by
    apply Resolved.Statement.counterReads_nil
    simp [Resolved.Statement.clockExpressions_commit]
  simp only [noReads, Counters.firstUnknown_nil, SqlState.statementRun, runStatement,
    Option.isNone_none, Bool.and_self, Bool.not_true, Bool.false_eq_true, ite_false]
  obtain ⟨⟨database, snapshot, clockState, counters⟩, fk, triggers⟩ := connection
  obtain ⟨changes, total, last⟩ := counters
  cases snapshot <;> cases total <;>
    simp [ranScriptStep, advanceRun, advanceWith, SqlTransition.counted, Output.ofStep,
      StatementExecution.ofAlternatives, statementOutput, Connection.afterStep, Connection.resolveState,
      RunStep.withOthers, haltError, Connection.afterError, Counters.apply_default] <;> rfl

/-- For every clock, index, connection and parameter list, if the statement resolves to this kind:
ROLLBACK outside a transaction reports a missing-transaction error and keeps the connection. Inside a
transaction it reports zero changes, restores the saved database and clears the snapshot. There is one execution in each case.
Proof sketch: specialize the step to its resolution. The resolution certificate gives the settings
of the next connection. Reduce the transition and output for each case. -/
@[step_rule] theorem runScriptStep_rollback_eq {context : ResolveContext} {clock : Option Clock} {index : Nat}
    {connection : Connection} {statement : Syntax.Statement} {parameters : List Value} {after : ResolveState}
    (found : resolveStatement context connection.resolveState statement = .ok (.rollback, after)) :
    runScriptStep context clock index connection statement parameters =
      match connection.state.snapshot with
      | none => .continued (.error ExecutionError.noActiveTransaction.primaryCode) connection []
      | some saved => .continued (.done 0) { connection with state := { connection.state with database := saved, snapshot := none } } [] := by
  have afterEq := (resolveStatement_certificate context _ _ _ _ found).after
  simp only [runScriptStep, runScriptStepWith, found]
  rw [afterEq, ResolveState.after_rollback]
  simp only [statementClock, Resolved.Statement.readsClock, Resolved.Statement.clockExpressions_rollback,
    List.any_nil, Bool.false_eq_true, ite_false]
  have noReads : Resolved.Statement.rollback.counterReads = [] := by
    apply Resolved.Statement.counterReads_nil
    simp [Resolved.Statement.clockExpressions_rollback]
  simp only [noReads, Counters.firstUnknown_nil, SqlState.statementRun, runStatement,
    Option.isNone_none, Bool.and_self, Bool.not_true, Bool.false_eq_true, ite_false]
  obtain ⟨⟨database, snapshot, clockState, counters⟩, fk, triggers⟩ := connection
  obtain ⟨changes, total, last⟩ := counters
  cases snapshot <;> cases total <;>
    simp [ranScriptStep, advanceRun, advanceWith, SqlTransition.counted, Output.ofStep,
      StatementExecution.ofAlternatives, statementOutput, Connection.afterStep, Connection.resolveState,
      RunStep.withOthers, haltError, Connection.afterError, Counters.apply_default] <;> rfl

/-- For every clock, index, connection and parameter list, if the statement resolves to this kind:
A setting pragma reports zero changes and installs the value computed by resolution. It keeps the
database, snapshot, clock and counters. There is one execution in each case.
Proof sketch: specialize the step to its resolution. The resolution certificate gives the settings
of the next connection. Reduce the transition and output for each case. -/
@[step_rule] theorem runScriptStep_setting_eq {context : ResolveContext} {clock : Option Clock} {index : Nat}
    {connection : Connection} {statement : Syntax.Statement} {parameters : List Value} {after : ResolveState}
    {setting : Syntax.PragmaSetting} {on : Bool}
    (found : resolveStatement context connection.resolveState statement = .ok (.setting setting on, after)) :
    runScriptStep context clock index connection statement parameters =
      .continued (.done 0) (connection.set on setting) [] := by
  have afterEq := (resolveStatement_certificate context _ _ _ _ found).after
  simp only [runScriptStep, runScriptStepWith, found]
  rw [afterEq, ResolveState.after_setting]
  simp only [statementClock, Resolved.Statement.readsClock, Resolved.Statement.clockExpressions_setting,
    List.any_nil, Bool.false_eq_true, ite_false]
  have noReads : (Resolved.Statement.setting setting on).counterReads = [] := by
    apply Resolved.Statement.counterReads_nil
    simp [Resolved.Statement.clockExpressions_setting]
  simp only [noReads, Counters.firstUnknown_nil, SqlState.statementRun, runStatement,
    Option.isNone_none, Bool.and_self, Bool.not_true, Bool.false_eq_true, ite_false]
  obtain ⟨⟨database, snapshot, clockState, counters⟩, fk, triggers⟩ := connection
  obtain ⟨changes, total, last⟩ := counters
  rw [ResolveState.set_eq]
  cases setting <;> cases total <;>
    simp [ranScriptStep, advanceRun, advanceWith, SqlTransition.counted, Output.ofStep, SqlState.publish,
      StatementExecution.ofAlternatives, statementOutput, Connection.afterStep, Connection.resolveState,
      RunStep.withOthers, haltError, step, Counters.apply_default] <;> rfl

end Belay.Sqlite.Model
