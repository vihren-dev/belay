import Belay.Sqlite.Model.Execution.State.SqlCountedLaws
import Belay.Sqlite.Model.Execution.Dispatch.SqlExecution
import Belay.Sqlite.Model.Values.Core.CountersLaws
import Belay.Sqlite.Model.Query.Steps.NestedAgreementLaws
import Belay.Sqlite.Model.Execution.Frame.SqlStateLaws
import Belay.Sqlite.Model.Execution.State.SchemaOnly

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
  have literal : literalStep 0 {} parameters statement database = step 0 {} parameters statement database := by
    cases statement <;> simp_all [literalStep, runStatement]
  have control : statement.isControl = false := by cases statement <;> simp_all [Resolved.Statement.isControl]
  have ordinary : advance position statement parameters { database := database } =
      ({ database := database } : SqlState).publish position (step 0 {} parameters statement database) := by
    cases statement <;> simp_all [advance, advanceRun, SqlState.statementRun, Resolved.Statement.counterReads,
      Resolved.Statement.clockExpressions, runStatement, advanceWith, Resolved.Statement.isControl]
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
  exact absurd (guard .begin (by simp)) (by decide)
```
-/

end Belay.Sqlite.Model
