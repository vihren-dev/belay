import Belay.Sqlite.Model.Queries.Evaluation.RunningSumExit
import Belay.Sqlite.Model.Queries.Evaluation.SumOrderFolds
import Belay.Sqlite.Model.Queries.Evaluation.SumValueLaws

set_option doc.verso true

namespace Belay.Sqlite.Model


/-- The exact test for the overflow of {lit}`SUM`: {lean}`(none : Option RangeExit)` when some
input converts to a double (the test does not apply: {lit}`SUM` is approximate and never
fails); else {name}`rangeExit` over the 64-bit range from zero, with the
{name}`Value.sumWeight` of each input. For example, the inputs
{lit}`9223372036854775807, 1, -1` give {name}`RangeExit.sometimes`. When each integer input is
in the signed 64-bit range, the case that the test gives describes the orders of the inputs
({lit}`sumOrderTest_describes`). Without that premise the case can be wrong: the inputs
{lit}`2^64, -(2^64)` give {name}`RangeExit.sometimes`, but each order fails. The test does not
check the premise. -/
def sumOrderTest (values : List Value) : Option RangeExit :=
  if values.all Value.sumIntegerClass then
    some (rangeExit int64Minimum int64Maximum 0 (values.map Value.sumWeight))
  else none

/-- For each state that is not approximate only without the overflow flag, and each value: the
state after the value has the same property. Proof sketch: only an integer overflow sets the
flag, and it also makes the state approximate. -/
theorem SumState.add_keeps_flag (state : SumState) (value : Value)
    (flag : state.approximate = false → state.overflow = false) :
    (state.add value).approximate = false → (state.add value).overflow = false := by
  unfold SumState.add
  cases value.sumInput? with
  | none => exact flag
  | some input =>
    cases input with
    | integer n =>
      cases approximate : state.approximate
      · dsimp only
        split
        · exact fun _ => flag approximate
        · unfold SumState.startApproximate SumState.addInteger SumState.addDouble
          dsimp only
          split <;> split <;> simp
      · dsimp only
        unfold SumState.addInteger SumState.addDouble
        dsimp only
        split <;> simp
    | double f =>
      cases approximate : state.approximate <;> dsimp only
      · unfold SumState.startApproximate SumState.addDouble
        dsimp only
        split <;> simp
      · simp [SumState.addDouble]

/-- For all values of which some converts to a double, and each state that is not approximate
only without the overflow flag: after the values, the state has no overflow flag. Proof sketch:
the first double makes the state approximate without the flag
({name}`SumState.add_keeps_flag` before it), and {name}`sumFold_approximate_safe` after it. -/
theorem sumFold_no_flag_of_double (values : List Value)
    (double : values.all Value.sumIntegerClass = false) : ∀ state : SumState,
    (state.approximate = false → state.overflow = false) →
    (values.foldl SumState.add state).overflow = false := by
  induction values with
  | nil => simp at double
  | cons head rest ih =>
    intro state flag
    rw [List.foldl_cons]
    by_cases headClass : head.sumIntegerClass = true
    · exact ih (by simpa [headClass] using double) _ (state.add_keeps_flag head flag)
    · unfold Value.sumIntegerClass at headClass
      split at headClass
      · rename_i f input
        apply sumFold_approximate_safe <;> unfold SumState.add <;> rw [input] <;>
          cases approximate : state.approximate <;>
          simp [SumState.startApproximate, SumState.addDouble] <;>
          (try split) <;> simp [flag approximate]
      all_goals simp at headClass

/-- For each value that is not TEXT, and whose integer, when it is an INTEGER, is in the 64-bit
range: its {name}`Value.sumWeight` is in the 64-bit range. NULL, REAL and BLOB have the weight
zero. The premise on TEXT is necessary for this proof, not for SQLite: TEXT reads as an integer
through {name}`realToI64`, and Lean does not compute the conversions of {name}`Float` in a proof. -/
theorem Value.sumWeight_inRange (value : Value)
    (whole : ∀ number, value = .integer number → fitsInt64Range number = true)
    (notText : ∀ bytes, value ≠ .text bytes) :
    int64Minimum ≤ value.sumWeight ∧ value.sumWeight ≤ int64Maximum := by
  cases value with
  | integer number => exact (fitsInt64Range_iff number).mp (whole number rfl)
  | text bytes => exact absurd rfl (notText bytes)
  | null | real _ | blob _ => simp [Value.sumWeight, Value.sumInput?, int64Minimum, int64Maximum]

/-- The test does not apply. For each function {lit}`input` from rows to values and each list
{lit}`rows`: if {name}`sumOrderTest` of the inputs gives {lean}`(none : Option RangeExit)`, then for
each arrangement of {lit}`rows`, the value of {lit}`SUM` over the inputs in that order is not the
{lit}`integer overflow` error. Proof sketch: some input converts to a double
({name}`sumFold_no_flag_of_double`). -/
theorem sumOrderTest_eq_none {β : Type} (input : β → Value) (rows : List β)
    (test : sumOrderTest (rows.map input) = none) :
    ∀ arranged : List β, arranged.Perm rows →
      (sumOf (arranged.map input)).sumValue.isNone = false := by
  intro arranged p
  have double : (arranged.map input).all Value.sumIntegerClass = false := by
    rw [(p.map input).all_eq]
    unfold sumOrderTest at test
    split at test <;> simp_all
  have flag := sumFold_no_flag_of_double _ double {} fun _ => rfl
  apply Bool.eq_false_iff.mpr
  intro fails
  have overflow := ((SumState.sumValue_isNone_iff _).mp fails).2.2
  simp only [sumOf] at overflow
  simp [flag] at overflow

/-- The law of the test. For each function {lit}`input` from rows to values, list {lit}`rows` and
case {lit}`outcome`: if {name}`sumOrderTest` of the inputs gives {lit}`outcome`, and the
{name}`Value.sumWeight` of the input of each row is in the 64-bit range, then {lit}`outcome`
describes the arrangements of {lit}`rows` for the property "{lit}`SUM` over the inputs in this
order is the {lit}`integer overflow` error". The range premise is necessary, as for
{name}`rangeExit_describes`. Proof sketch: in each order, {lit}`SUM` fails exactly when a running
sum leaves the range ({name}`sumFold_fails_iff`), and {name}`rangeExit_describes` gives the case. -/
theorem sumOrderTest_describes {β : Type} (input : β → Value) (rows : List β) (outcome : RangeExit)
    (test : sumOrderTest (rows.map input) = some outcome)
    (inRange : ∀ row ∈ rows,
      int64Minimum ≤ (input row).sumWeight ∧ (input row).sumWeight ≤ int64Maximum) :
    outcome.Describes (fun arranged => (sumOf (arranged.map input)).sumValue.isNone = true)
      rows := by
  unfold sumOrderTest at test
  split at test
  · rename_i classes
    cases test
    have holds := rangeExit_describes int64Minimum int64Maximum 0 (fun row => (input row).sumWeight)
      rows (by decide) inRange
    rw [List.map_map]
    refine (RangeExit.describes_congr _ fun arranged p => ?_).mp holds
    have arrangedClasses : ∀ value ∈ arranged.map input, value.sumIntegerClass = true := by
      rw [← List.all_eq_true, (p.map input).all_eq]
      exact classes
    rw [sumOf, sumFold_fails_iff _ arrangedClasses {} rfl (by decide), List.map_map]
    rfl
  · cases test

/-- The test is exact. For each function {lit}`input`, list {lit}`rows` and case {lit}`outcome`:
if no input converts to a double and the weight of each input is in the 64-bit range, then
{name}`sumOrderTest` gives {lit}`outcome` if and only if {lit}`outcome` describes the arrangements
of {lit}`rows` for the overflow of {lit}`SUM`. Proof sketch: {name}`sumOrderTest_describes` and
{name}`RangeExit.describes_unique`. -/
theorem sumOrderTest_eq_some_iff {β : Type} (input : β → Value) (rows : List β)
    (classes : (rows.map input).all Value.sumIntegerClass = true)
    (inRange : ∀ row ∈ rows,
      int64Minimum ≤ (input row).sumWeight ∧ (input row).sumWeight ≤ int64Maximum)
    (outcome : RangeExit) :
    sumOrderTest (rows.map input) = some outcome ↔
      outcome.Describes (fun arranged => (sumOf (arranged.map input)).sumValue.isNone = true)
        rows := by
  have holds := sumOrderTest_describes input rows
    (rangeExit int64Minimum int64Maximum 0 ((rows.map input).map Value.sumWeight))
    (by simp only [sumOrderTest, classes, ite_true]) inRange
  refine ⟨fun test => sumOrderTest_describes input rows outcome test inRange, fun d => ?_⟩
  rw [← RangeExit.describes_unique holds d]
  simp only [sumOrderTest, classes, ite_true]

/-- The aggregate form. For each context, operand, list of rows and case {lit}`outcome`: if
{name}`sumOrderTest` of the operand values gives {lit}`outcome`, and the weight of each operand
value is in the 64-bit range, then {lit}`outcome` describes the arrangements of the rows for the
property "{name}`Resolved.Aggregate.fails` of {lit}`sum` over this order". Proof sketch:
{name}`Resolved.Aggregate.fails_sum` and {name}`sumOrderTest_describes`. -/
theorem Resolved.Aggregate.sum_fails_describes (context : Resolved.EvalContext)
    (operand : Resolved.Expr) (rows : List (List Value)) (outcome : RangeExit)
    (test : sumOrderTest (rows.map (operand.eval context)) = some outcome)
    (inRange : ∀ row ∈ rows, int64Minimum ≤ (operand.eval context row).sumWeight ∧
      (operand.eval context row).sumWeight ≤ int64Maximum) :
    outcome.Describes (fun arranged => (Aggregate.sum operand).fails context arranged = true)
      rows :=
  sumOrderTest_describes _ rows outcome test inRange

/-!
# The exact test for the overflow of {lit}`SUM` over each order of its inputs

SQLite does not fix the order in which {lit}`SUM` reads the rows of a group. Over the integer
inputs of a group, the order decides whether a running sum leaves the 64-bit range and
{lit}`SUM` fails with {lit}`integer overflow`. {name}`sumOrderTest` gives one of three cases
from three sums of the inputs, and {name}`sumOrderTest_describes` proves the case for each
arrangement. An input that converts to a double makes {lit}`SUM` approximate, so it never fails
({name}`sumOrderTest_eq_none`), and the test does not apply.

The premise that each integer input is in the 64-bit range is the caller's. The model does not
bound a stored integer: {name}`Value.integer` holds each Lean integer, and
{name}`Value.sumInput?` gives it unchanged. {name}`Value.sumWeight_inRange` gives the premise
for NULL, REAL, BLOB and in-range INTEGER cells.
-/

end Belay.Sqlite.Model
