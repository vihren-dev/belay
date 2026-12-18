module

public import Belay.Sqlite.Model.Execution.Dispatch.ScriptRun
public import Belay.Sqlite.Model.Query.Steps.PermittedRun
import all Belay.Sqlite.Model.Execution.Dispatch.AdvanceRun
import all Belay.Sqlite.Model.Execution.Dispatch.ConnectionStep
import all Belay.Sqlite.Model.Execution.Dispatch.ExecutionEffectsLaws
import all Belay.Sqlite.Model.Execution.Dispatch.PossibleOutput
import all Belay.Sqlite.Model.Execution.Dispatch.ScriptRun
import all Belay.Sqlite.Model.Execution.Dispatch.ScriptRunContinuedLaws
import all Belay.Sqlite.Model.Execution.Dispatch.StatementExecution
import all Belay.Sqlite.Model.Execution.Dispatch.StatementOutput
import all Belay.Sqlite.Model.Execution.Dispatch.StatementStep
import all Belay.Sqlite.Model.Execution.Dispatch.StepCatalogLiteralLaws
import all Belay.Sqlite.Model.Execution.Dispatch.StepOutput
import all Belay.Sqlite.Model.Execution.Dispatch.SuccessfulScriptEffectsLaws
import all Belay.Sqlite.Model.Execution.Frame.FailedStepFrameLaws
import all Belay.Sqlite.Model.Execution.State.Clock
import all Belay.Sqlite.Model.Execution.State.Connection
import all Belay.Sqlite.Model.Execution.State.Outcome
import all Belay.Sqlite.Model.Execution.State.Output
import all Belay.Sqlite.Model.Execution.State.SqlCounted
import all Belay.Sqlite.Model.Execution.State.SqlState
import all Belay.Sqlite.Model.Execution.State.StatementOutput
import all Belay.Sqlite.Model.Execution.State.StatementRun

public section

set_option doc.verso true

namespace Belay.Sqlite.Model

/-- For every continuing statement and each of its executions with a non-error output,
the next connection has the resolution state returned by {name}`resolveStatement`.
This includes every production of an INSERT from a query. An error imposes no condition.
Proof sketch: a successful ordinary step has the catalog of its resolved effect. The
alternative productions of an INSERT change only its target rows. Transaction control
and setting statements have one execution, whose snapshot and settings follow the
transition of the resolver. -/
theorem runScriptStep_resolveState {context : ResolveContext} {clock : Option Clock} {index : Nat}
    {c next : Connection} {statement : Syntax.Statement} {parameters : List Value} {output : Output}
    {others : List StatementExecution} {resolved : Resolved.Statement} {after : ResolveState}
    (found : resolveStatement context c.resolveState statement = .ok (resolved, after))
    (step : runScriptStep context clock index c statement parameters = .continued output next others)
    {execution : StatementExecution} (member : execution ∈ (RunStep.continued output next others).executions)
    (ok : execution.output.isError = false) : execution.next.resolveState = after := by
  have stateEq := (resolveStatement_certificate context _ _ _ _ found).after
  by_cases single : resolved.fromQuery = false
  · obtain rfl := runScriptStep_others step found single
    simp only [RunStep.executions, List.mem_singleton] at member
    subst execution
    change next.resolveState = after
    change output.isError = false at ok
    by_cases ordinary : resolved.isControl = false
    · obtain ⟨value, database, _, success, rfl⟩ := runScriptStep_effect found ordinary step ok
      have notSetting : ∀ setting on, resolved ≠ .setting setting on := by
        intro setting on equal
        subst resolved
        simp [Resolved.Statement.isControl_eq] at ordinary
      have catalog := (literalStep_success_catalog notSetting success).1
      rw [stateEq, ResolveState.after_of_isControl _ ordinary]
      simp [Connection.resolveState, catalog]
    · obtain ⟨actual, after', value, same, _, _, _, observed, transition⟩ := runScriptStep_ran step
      rw [found] at same
      cases same
      rw [transition, stateEq]
      rw [observed] at ok
      cases resolved <;> simp only [Resolved.Statement.isControl_eq] at ordinary <;> try contradiction
      all_goals try cases ‹Syntax.PragmaSetting›
      all_goals cases snapshot : c.state.snapshot <;>
        simp [ResolveState.after_begin, ResolveState.after_commit, ResolveState.after_rollback,
          ResolveState.after_setting, ResolveState.set_eq, Connection.resolveState,
          Connection.afterStep, advanceRun, advanceWith, SqlTransition.counted, snapshot, SqlState.statementRun,
          runStatement, Model.step, SqlState.publish, Output.ofStep, haltError, SqlState.finish, Output.isError] at *
  · obtain ⟨target, cells, source, clauses, returning, algorithm, subqueries, rfl⟩ :=
      Resolved.Statement.fromQuery_form (by simpa using single)
    obtain ⟨rows, counters, written⟩ := runScriptStep_insertSelect_frame step found execution member ok
    rw [written, stateEq, ResolveState.after_of_isControl _ (by rw [Resolved.Statement.isControl_eq])]
    simp [Connection.resolveState, Database.setRows_catalog, Resolved.Statement.applyCatalog_eq]

end Belay.Sqlite.Model
