module

public import Belay.Sqlite.Model.Execution.Claims.EffectSatisfiesLaws
public import Belay.Sqlite.Model.Execution.Dispatch.ForeignKeyWrites
public import Belay.Sqlite.Model.Mutation.ForeignKeys.CounterBoundLaws
public import Belay.Sqlite.Model.Mutation.ForeignKeys.ResultLaws
import Belay.Sqlite.Model.Mutation.ForeignKeys.CounterBoundLaws
import Belay.Sqlite.Model.Mutation.ForeignKeys.KeyStateLaws
import Belay.Sqlite.Model.Mutation.ForeignKeys.ResultLaws
import all Belay.Sqlite.Model.Execution.Claims.EffectSatisfiesLaws
import all Belay.Sqlite.Model.Execution.Dispatch.ForeignKeyWrites
import all Belay.Sqlite.Model.Execution.Frame.StepExtensionLaws
import all Belay.Sqlite.Model.Execution.State.KeyRun
import all Belay.Sqlite.Model.Execution.State.Outcome

public section

set_option doc.verso true

/-! The row-engine boundary for the global FK counter invariant. Successful and FAIL writes
publish their rows only at counter zero; the SQL run restores input or snapshot rows for other
failures. Nested bookkeeping leaves both the rows and the FK counter unchanged. -/

namespace Belay.Sqlite.Model

/-- For every input with valid selected row references and row-engine result whose success
or FAIL state has the counter bound, {name}`keyRun` satisfies the row-reference fact on every
database that SQL can retain from its effect. Other error carriers impose no requirement.
Proof sketch: published success and FAIL states have counter zero; a raw error can carry
FAIL as its reason, but its database is the input. Rollback restores a separately checked
snapshot in the SQL run rather than retaining the raw rollback carrier. -/
theorem keyRun_rowReferences {input : Database}
    (inputHolds : input.RowReferencesHold input.catalog.foreignKeyMapping) (target : Nat) (plain : Bool)
    {result : Except KeyStop KeyState}
    (bound : ResultHolds (KeyState.CounterBound input.catalog) (KeyStop.CounterBound input.catalog) result) :
    (keyRun input target plain result).effect.Satisfies
      (fun database => database.RowReferencesHold database.catalog.foreignKeyMapping) := by
  intro database kept
  cases result with
  | error stop =>
    cases stop with
    | undescribed => simp [keyRun] at kept
    | error reason state =>
      simp only [keyRun, reduceCtorEq, Except.error.injEq, Prod.mk.injEq, false_or] at kept
      exact kept.2 ▸ inputHolds
    | stopped algorithm state =>
      cases algorithm with
      | rollback => simp [keyRun] at kept
      | fail =>
        simp only [keyRun] at kept
        split at kept
        · simp at kept
        · rename_i zero
          simp only [Bool.not_eq_true, bne_eq_false_iff_eq] at zero
          simp only [Except.error.injEq, Prod.mk.injEq, true_and, reduceCtorEq, false_or] at kept
          subst database
          rw [ResultHolds.error_iff, KeyStop.counterBound_fail_iff] at bound
          simpa only [KeyState.database_catalog] using bound.zero zero
  | ok state =>
    simp only [keyRun] at kept
    split at kept
    · simp at kept
    · rename_i zero
      simp only [Bool.not_eq_true, bne_eq_false_iff_eq] at zero
      simp only [Except.ok.injEq, reduceCtorEq, or_false] at kept
      subst database
      rw [ResultHolds.ok_iff] at bound
      simpa only [KeyState.database_catalog] using bound.zero zero

end Belay.Sqlite.Model
