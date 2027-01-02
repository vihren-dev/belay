import BelaySqlite.CleanupStatement
import BelayRelational.Finite.Laws
import BelaySqliteDomain

set_option doc.verso true

/-! Connect the specialized scan to the expression evaluator and the row list. -/

namespace BelaySqlite.Cleanup
open Belay.Sqlite.Model

/-- In every context, the resolved comparison returns exactly the selected
polarity on the first cell. Proof sketch: split the operator and inspect
the cell storage class. Conversion of text to a number preserves non-NULL values. -/
theorem predicate_truth (b : Bool) (c : Resolved.EvalContext) (r : Row) :
    Resolved.truthy ((predicate b).eval c r.values) = selected b r := by
  obtain ⟨_, xs⟩ := r
  cases xs with
  | nil => cases b <;> rfl
  | cons x _ =>
    cases b <;> cases x <;> try rfl
    · rename_i bytes
      change Resolved.truthy (Comparison.apply .is (numericText bytes) .null) = false
      simp [Comparison.apply, Resolved.numericText_isNull]
    · rename_i bytes
      change Resolved.truthy (Comparison.apply .isNot (numericText bytes) .null) = true
      simp [Comparison.apply, Resolved.numericText_isNull]

/-- For either polarity and every environment, the comparison has no fault.
Proof sketch: neither operand can fail and comparison introduces no fault. -/
theorem predicate_clean (b : Bool) (c : Resolved.EvalContext) (xs : List Value) :
    ((predicate b).evaluate c xs).2 = .none := by
  cases b <;> rfl

/-- Every occurrence belongs to exactly one polarity, including a NULL.
Proof sketch: split on the first cell's NULL test. -/
theorem complement (b : Bool) (r : Row) : selected (!b) r = !selected b r := by
  unfold selected
  split <;> rfl

/-- For either polarity and every input list, {name}`pick` equals
{name}`List.filter` by {name}`selected` at that polarity.
Proof sketch: project away the keys introduced by ofList. -/
theorem pick_eq (b : Bool) (rows : List Row) : pick b rows = rows.filter (selected b) := by
  simp [pick]

end BelaySqlite.Cleanup
