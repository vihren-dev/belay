import Belay.Sqlite.Model.Queries.Evaluation.RunningSumRange
import Belay.Sqlite.Model.Queries.Evaluation.SumBoundLaws

set_option doc.verso true

namespace Belay.Sqlite.Model

/-!
# When {lit}`SUM` fails, for one order of its inputs

{lit}`SUM` reads each input through {name}`Value.sumInput?`. This file proves, for one order of the
inputs: when each input is NULL or converts to an integer, {lit}`SUM` fails exactly when a running
sum of the integers leaves the 64-bit range ({name}`StaysWithin`). TEXT that reads as an integer
counts as that integer. {lit}`SumOrderTest.lean` proves that an input that converts to a double
prevents the failure.
-/

/-- The integer that a value adds to the exact sum of {lit}`SUM`: the integer of
{name}`Value.sumInput?`, or zero for NULL and for a value that converts to a double. A zero weight
does not change a running sum, so NULL has the effect of an input that {lit}`SUM` skips. -/
def Value.sumWeight (value : Value) : Int :=
  match value.sumInput? with
  | some (.integer number) => number
  | some (.double _) | none => 0

/-- Whether a value keeps {lit}`SUM` exact: NULL, or a value that {name}`Value.sumInput?` converts
to an integer. A REAL, a BLOB and TEXT that does not read as an integer convert to a double. -/
def Value.sumIntegerClass (value : Value) : Bool :=
  match value.sumInput? with
  | some (.double _) => false
  | some (.integer _) | none => true

/-- For all values {lit}`value` and {lit}`other` with the same {name}`Value.sumInput?`, and each
state: adding {lit}`value` gives the same state as adding {lit}`other`. Proof sketch:
{name}`SumState.add` reads its value only through {name}`Value.sumInput?`, so a rewrite with the
premise makes the two states equal. -/
theorem SumState.add_of_sumInput {value other : Value} (same : value.sumInput? = other.sumInput?)
    (state : SumState) : state.add value = state.add other := by
  unfold SumState.add; rw [same]

/-- For each integer: {name}`fitsInt64Range` holds if and only if the integer is in the range from
{name}`int64Minimum` to {name}`int64Maximum`. Proof sketch: unfold {name}`fitsInt64Range`; the
Boolean test is the two inclusive bounds. -/
theorem fitsInt64Range_iff (value : Int) :
    fitsInt64Range value = true ↔ int64Minimum ≤ value ∧ value ≤ int64Maximum := by
  simp [fitsInt64Range]

/-- For all values each of which is NULL or converts to an integer
({name}`Value.sumIntegerClass`), and each approximate state with the overflow flag and
at least one input: after the values, the state is still approximate with the flag and at least
one input. Proof sketch: induction on the values; NULL leaves the state, and an integer keeps the
flag ({name}`SumState.add_integer_overflowed`). -/
theorem sumFold_overflowed_classes (values : List Value)
    (classes : ∀ value ∈ values, value.sumIntegerClass = true) : ∀ state : SumState,
    state.approximate = true → state.overflow = true → state.count ≠ 0 →
    (values.foldl SumState.add state).approximate = true ∧
      (values.foldl SumState.add state).overflow = true ∧
      (values.foldl SumState.add state).count ≠ 0 := by
  induction values with
  | nil => exact fun state a o c => ⟨a, o, c⟩
  | cons head rest ih =>
    intro state approximate overflow count
    have later := ih fun value m => classes value (List.mem_cons_of_mem _ m)
    have headClass := classes head (List.mem_cons_self ..)
    unfold Value.sumIntegerClass at headClass
    rw [List.foldl_cons]
    split at headClass
    · simp at headClass
    · rename_i number input
      obtain ⟨a, o, c⟩ := SumState.add_integer_overflowed state number approximate overflow
      rw [SumState.add_of_sumInput (other := .integer number) (by rw [input]; rfl)]
      exact later _ a o (by omega)
    · rename_i input
      rw [show state.add head = state by unfold SumState.add; rw [input]]
      exact later state approximate overflow count

/-- {lit}`SUM` over integers, in one order. For all values each of which is NULL or converts to an
integer ({name}`Value.sumIntegerClass`), and each
state that is not approximate and whose sum is in the 64-bit range: the value of {lit}`SUM` after
the values is the {lit}`integer overflow` error if and only if some running sum of their
{name}`Value.sumWeight` from the sum of the state leaves the 64-bit range.
Proof sketch: induction on the values. NULL has the weight zero and leaves the state. An integer
whose new sum fits continues exactly ({name}`SumState.add_integer_exact`); the first integer whose
new sum does not fit sets the overflow flag, which stays ({name}`sumFold_overflowed_classes`). -/
theorem sumFold_fails_iff (values : List Value)
    (classes : ∀ value ∈ values, value.sumIntegerClass = true) : ∀ state : SumState,
    state.approximate = false → fitsInt64Range state.integerSum = true →
    ((values.foldl SumState.add state).sumValue.isNone = true ↔
      ¬ StaysWithin int64Minimum int64Maximum state.integerSum (values.map Value.sumWeight)) := by
  induction values with
  | nil =>
    intro state exact fits
    rw [List.foldl_nil, SumState.sumValue_isNone_iff, List.map_nil, staysWithin_nil,
      ← fitsInt64Range_iff]
    simp [exact, fits]
  | cons head rest ih =>
    intro state exact fits
    have later := ih fun value m => classes value (List.mem_cons_of_mem _ m)
    have headClass := classes head (List.mem_cons_self ..)
    rw [List.foldl_cons, List.map_cons, staysWithin_cons, ← fitsInt64Range_iff]
    unfold Value.sumIntegerClass at headClass
    split at headClass
    · simp at headClass
    · rename_i number input
      have weight : head.sumWeight = number := by unfold Value.sumWeight; rw [input]
      rw [SumState.add_of_sumInput (other := .integer number) (by rw [input]; rfl), weight]
      by_cases step : fitsInt64Range (state.integerSum + number) = true
      · rw [SumState.add_integer_exact state number exact step]
        simpa [fits] using
          later { state with count := state.count + 1, integerSum := state.integerSum + number }
            exact step
      · have leaves : fitsInt64Range (state.integerSum + number) = false := by simpa using step
        obtain ⟨a, o, c⟩ := SumState.add_integer_overflows state number exact leaves
        obtain ⟨a', o', c'⟩ := sumFold_overflowed_classes rest
          (fun value m => classes value (List.mem_cons_of_mem _ m)) _ a o (by omega)
        refine ⟨fun _ ⟨_, stays⟩ => step ?_,
          fun _ => (SumState.sumValue_isNone_iff _).mpr ⟨c', a', o'⟩⟩
        exact (fitsInt64Range_iff _).mpr (by simpa using stays 0)
    · rename_i input
      have weight : head.sumWeight = 0 := by unfold Value.sumWeight; rw [input]
      rw [show state.add head = state by unfold SumState.add; rw [input], weight, Int.add_zero]
      simpa [fits] using later state exact fits

end Belay.Sqlite.Model
