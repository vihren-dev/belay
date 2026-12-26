import Belay.Sqlite.Claims.Determinism
import ExecutionViewComposition
import MigrationPatterns

set_option doc.verso true
set_option maxRecDepth 8192
set_option exponentiation.threshold 2048

namespace MigrationCompositionExamples
open Belay.Sqlite Belay.Sqlite.Model ExecutionViewComparisonExamples

/-- This migration stores its statement-indexed clock value while returning no SQL output. -/
def clockWrite : Sql Unit :=
  let (statement, values) := (sql r"UPDATE t SET x=CURRENT_TIMESTAMP WHERE id=1").statements[0]
  .exec statement values fun _ => .pure ()

/-- Every branch of the migrated constant read has the same value and visible query
output. Its changed connection is absent from this weak observation. -/
private theorem clock_after_unique (result : SqlRun Nat) :
    (Migration.after clockWrite one).Branch initial.clock initial.index initial.connection result ↔
      result = (Migration.after clockWrite one).runFrom initial.clock initial.index initial.connection :=
  Sql.branch_iff_actual _ _ _ _ result (by decide +kernel)

/-- The clock-writing migration weakly preserves the constant query at this context.
This is a nonvacuous preservation claim, checked over the actual and every branch.
Proof sketch: kernel evaluation compares the two actual observations; the unique
branches give the same observed set. -/
theorem clock_weak_preservation : Migration.Domain clockWrite (fun _ => True) initial ∧
    Migration.PreservesAt clockWrite (fun _ => True) one initial := by
  refine ⟨⟨True.intro, by decide +kernel⟩, ?_⟩
  intro _
  apply observationProfile_eq_iff.mpr
  · intro observed
    change (∃ result, one.Branch initial.clock initial.index initial.connection result ∧ _) ↔
      (∃ result, (Migration.after clockWrite one).Branch initial.clock initial.index initial.connection result ∧ _)
    simp only [one_unique, clock_after_unique, exists_eq_left]
    rfl

/-- Moving a constant read before the migration shifts the stored clock value by one
statement. Weak preservation therefore does not imply full commutation, even though
both orders return 7 and expose the same constant row. Proof sketch: project the final
stored rows from actual full equality and reduce the unequal dates. -/
theorem clock_blocks_full_commutation : ¬ Migration.CommutesAt clockWrite (fun _ => True) one initial := by
  intro same
  have rows := congrArg (fun observed => observed.2.connection.state.database.rowsAt 0)
    (Sql.profile_samples (s := initial) (same clock_weak_preservation.1) (by decide +kernel))
  have different :
      ((Migration.before one clockWrite).runFrom initial.clock initial.index initial.connection).connection.state.database.rowsAt 0 ≠
      ((Migration.after clockWrite one).runFrom initial.clock initial.index initial.connection).connection.state.database.rowsAt 0 := by
    decide +kernel
  exact different rows

/-- A hidden BEGIN changes the saved transaction snapshot despite equal raw step count
and returned value. Complete connection equality must retain that snapshot. -/
theorem snapshot_blocks_full :
    let begin : Sql Nat := (send (sql r"BEGIN")).bind fun _ => .pure 7
    ¬ (Sql.View.quiet one).EquivAt (Sql.View.quiet begin) initial := by
  dsimp only
  intro same
  have snapshots := congrArg (fun observed => observed.2.connection.state.snapshot.isSome) (Sql.profile_samples (s := initial) same (by decide +kernel))
  have impossible : false = true := snapshots
  cases impossible

#print axioms clock_weak_preservation
#print axioms clock_blocks_full_commutation
#print axioms snapshot_blocks_full
#print axioms ExecutionViewComparisonExamples.not_full_extra_step
#print axioms MigrationPatternExamples.counters_remain_visible
end MigrationCompositionExamples
