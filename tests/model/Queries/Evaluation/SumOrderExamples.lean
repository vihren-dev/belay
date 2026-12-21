import Belay.Sqlite.Model.Queries.Evaluation.SumOrderTest

set_option doc.verso true

/-!
# Examples of the exact test for the overflow of {lit}`SUM`

The kernel evaluates {lit}`sumOrderTest` and {lit}`rangeExit` on literal inputs. The law
{lit}`sumOrderTest_describes` turns a result into a fact about each order of the inputs.
-/

namespace Belay.Sqlite.Model.SumOrderExamples

open Belay.Sqlite.Model

/-- The largest 64-bit integer as a value. -/
def maxValue : Value := .integer 9223372036854775807

/-- The inputs {lit}`MAX, 1, -1`: the order {lit}`MAX, 1, -1` overflows, and the order
{lit}`MAX, -1, 1` does not. -/
example : sumOrderTest [maxValue, .integer 1, .integer (-1)] = some .sometimes := by
  decide +kernel

/-- The inputs {lit}`MAX, 1`: each order overflows, because the exact total is outside the
range. -/
example : sumOrderTest [maxValue, .integer 1] = some .always := by decide +kernel

/-- The inputs {lit}`MAX, -1, -1`: no order overflows. -/
example : sumOrderTest [maxValue, .integer (-1), .integer (-1)] = some .never := by
  decide +kernel

/-- No inputs: no order overflows. -/
example : sumOrderTest [] = some .never := by decide +kernel

/-- NULL has the weight zero and does not change the case. -/
example : sumOrderTest [maxValue, .null, .integer 1] = some .always := by decide +kernel

/-- TEXT that reads as an integer counts as that integer. -/
example : sumOrderTest [maxValue, .text "1".toUTF8.toList] = some .always := by decide +kernel

/-- A REAL input makes {lit}`SUM` approximate, so no order fails. -/
example : sumOrderTest [maxValue, .integer 1, .real 0] = some .never := by decide +kernel

/-- A weight outside the 64-bit range: the test gives no case. Each order of
{lit}`2^64, -(2^64)` fails at its first input, but {name}`rangeExit` alone gives
{name}`RangeExit.sometimes`. -/
example : sumOrderTest [.integer (2 ^ 64), .integer (-(2 ^ 64))] = none := by decide +kernel

/-- An input that converts to a double comes before the range check: with a REAL input, a weight
outside the 64-bit range still gives {name}`RangeExit.never`, because {lit}`SUM` is approximate. -/
example : sumOrderTest [.integer (2 ^ 64), .real 0] = some .never := by decide +kernel

/-- The model's {lit}`SUM` agrees with the test on one order: {lit}`MAX, 1, -1` fails, and
{lit}`MAX, -1, 1` does not. -/
example : (sumOf [maxValue, .integer 1, .integer (-1)]).sumValue.isNone = true ∧
    (sumOf [maxValue, .integer (-1), .integer 1]).sumValue.isNone = false := by decide +kernel

/-- Each order of {lit}`MAX, 1` fails, by the law of the test. -/
example : ∀ arranged : List Value, arranged.Perm [maxValue, .integer 1] →
    (sumOf arranged).sumValue.isNone = true := by
  have holds := sumOrderTest_describes id [maxValue, .integer 1] .always (by decide +kernel)
  simpa [RangeExit.Describes] using holds

/-- Some order of {lit}`MAX, 1, -1` fails and some order does not, by the law of the test. -/
example : (∃ arranged : List Value, arranged.Perm [maxValue, .integer 1, .integer (-1)] ∧
      (sumOf arranged).sumValue.isNone = true) ∧
    ∃ arranged : List Value, arranged.Perm [maxValue, .integer 1, .integer (-1)] ∧
      ¬ (sumOf arranged).sumValue.isNone = true := by
  have holds := sumOrderTest_describes id [maxValue, .integer 1, .integer (-1)] .sometimes
    (by decide +kernel)
  simpa only [RangeExit.Describes, List.map_id] using holds

/-- The range premise of {lit}`rangeExit_describes` is necessary. The weights
{lit}`[2^64, -(2^64)]` have the sum zero, and the test gives {lit}`RangeExit.sometimes`. -/
example : rangeExit int64Minimum int64Maximum 0 [2 ^ 64, -(2 ^ 64)] = .sometimes := by
  decide +kernel

/-- But each of the two arrangements of {lit}`[2^64, -(2^64)]` leaves the range at its first
weight, so the true case is {lit}`RangeExit.always`. -/
example : ¬ StaysWithin int64Minimum int64Maximum 0 [2 ^ 64, -(2 ^ 64)] ∧
    ¬ StaysWithin int64Minimum int64Maximum 0 [-(2 ^ 64), 2 ^ 64] :=
  ⟨fun stays => absurd (stays 1) (by decide +kernel),
    fun stays => absurd (stays 1) (by decide +kernel)⟩

/-- The test over a general range: from the start {lit}`5` in {lit}`[-6, 10]`, the weights
{lit}`[4, -6, 4]` give {lit}`RangeExit.sometimes`. -/
example : rangeExit (-6) 10 5 [4, -6, 4] = .sometimes := by decide +kernel

/-- The order {lit}`-6, 4, 4` stays in the range: the running sums are 5, -1, 3 and 7. -/
example : StaysWithin (-6) 10 5 [-6, 4, 4] := fun k =>
  match k with
  | 0 | 1 | 2 | 3 => by decide
  | k + 4 => by simp [List.take_succ_cons]

/-- The order {lit}`4, 4, -6` leaves the range: its second running sum is 13. -/
example : ¬ StaysWithin (-6) 10 5 [4, 4, -6] := fun stays => absurd (stays 2) (by decide)

end Belay.Sqlite.Model.SumOrderExamples
