module

public import Belay.Sqlite.Model.Execution.Dispatch.SqlAdvance
public import Belay.Sqlite.Model.Execution.Dispatch.Step
public import Belay.Sqlite.Model.Execution.State.SchemaOnly
import Belay.Sqlite.Model.Resolution.Scope.StatementControlLaws
import Belay.Sqlite.Model.Resolution.Write.StatementExpressionsLaws
import all Belay.Sqlite.Model.Execution.Dispatch.AdvanceRun
import all Belay.Sqlite.Model.Execution.Dispatch.SqlAdvance
import all Belay.Sqlite.Model.Execution.Dispatch.SqlExecution
import all Belay.Sqlite.Model.Execution.Dispatch.StatementStep
import all Belay.Sqlite.Model.Execution.Dispatch.Step
import all Belay.Sqlite.Model.Execution.Frame.SqlStateLaws
import all Belay.Sqlite.Model.Execution.State.Outcome
import all Belay.Sqlite.Model.Execution.State.SchemaOnly
import all Belay.Sqlite.Model.Execution.State.SqlCounted
import all Belay.Sqlite.Model.Execution.State.SqlCountedLaws
import all Belay.Sqlite.Model.Execution.State.SqlState
import all Belay.Sqlite.Model.Execution.State.StatementRun

public section

set_option doc.verso true

/-! Schema-only proof laws for the full SQL executor. Keeping these guarded
conveniences separate leaves the statement and transaction semantics in one module. -/

namespace Belay.Sqlite.Model

/-- For every clock value, counters, list of values, statement, database, reason and kept database: if
{name}`step` fails with the reason and the kept database, the kept database is the input database.
Proof sketch: every error branch of {name}`step` keeps its input. -/
theorem step_error_keeps {clock : Int} {counters : Counters} {parameters : List Value} {statement : Resolved.Statement}
    {database kept : Database} {reason : ExecutionError}
    (failed : step clock counters parameters statement database = .error (reason, kept)) : kept = database := by
  cases statement <;> simp only [step, dispatchedEffect, queryEffect] at failed
  all_goals (repeat' split at failed)
  all_goals first | (cases failed; rfl) | cases failed

/-- For every position, list of values and idle database, a guarded schema statement with the
values uses the primitive transition at the clock value 0 with the values: success continues with the result, and an error halts with the
error at the position over the input database. The proof splits on the statement, uses
the guard to exclude transaction control and literal-write constructors, and
{name}`step_error_keeps` for the database of an error. -/
theorem advance_schemaOnly
    (guard : SchemaOnly [statement]) :
    advance position statement parameters { database := database } =
      match step 0 {} parameters statement database with
      | .ok result => .next { database := result }
      | .error (reason, _) => .halt (.failure position reason database) := by
  have first := guard statement (by simp)
  have reads := Resolved.Statement.counterReads_definition first
  have ordinary : advance position statement parameters { database := database } =
      ({ database := database } : SqlState).publish position (step 0 {} parameters statement database) := by
    rcases Resolved.Statement.definition_cases first with ⟨_, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ <;>
      simp [advance, advanceRun, SqlState.statementRun, reads, runStatement, advanceWith]
  rw [ordinary]
  cases stepped : step 0 {} parameters statement database with
  | ok result => rfl
  | error failure =>
    obtain ⟨reason, kept⟩ := failure
    have same := step_error_keeps stepped
    subst same
    simp [SqlState.publish]

/-!
```lean
example : Belay.Sqlite.Model.SchemaOnly [] := by
  intro statement member
  simp at member
example : ¬ Belay.Sqlite.Model.SchemaOnly [Belay.Sqlite.Model.Resolved.Statement.begin] := by
  intro guard
  exact absurd (guard .begin (by simp)) (by simp [Belay.Sqlite.Model.Resolved.Statement.kind_begin])
```
-/

end Belay.Sqlite.Model
