import Belay.Sqlite.Model.Certificates.WindowStep
import Belay.Sqlite.Model.Certificates.Check

set_option doc.verso true

/-!
# OFFSET and LIMIT as a step, on small tie groups

The kernel evaluates the window step on tie groups of natural numbers ({lit}`decide +kernel`).
The arrangement of a group that the window cuts selects the rows that it keeps; the order of the
rows inside a kept group does not change the result, because the result keeps each group as a bag.
-/

namespace Belay.Sqlite.Model.Certificates.WindowExamples

open Belay.Sqlite.Model.Bags Belay.Sqlite.Model.Certificates.Step

/-- No run of the window step fails. -/
def neverFails {R : Type} (_ : R) : Bool := false

/-- Two rankings are the same when they are equal. -/
def sameRanking (a b : Ranked Nat) : Bool := decide (a = b)

-- The sample keeps the rows that OFFSET 1 and LIMIT 2 take from the sorted rows.
example : ((window 1 (some 2)).sample [[1, 2], [3, 4]]).flatten = [2, 3] := by decide +kernel
example : ((window 1 (some 2)).sample [[1, 2], [3, 4]]).flatten =
    slice 1 (some 2) [1, 2, 3, 4] := by
  decide +kernel

-- LIMIT 1 over one tie group of two rows: the arrangement `[2, 1]` keeps `2`.
example : (window 0 (some 1)).checkWith neverFails sameRanking [[1, 2]] [[2, 1]]
    [Bag.ofList [2]] = true := by
  decide +kernel

/-- LIMIT 1 over the tie group of {lean}`1` and {lean}`2` permits the result with {lean}`2` only:
the law of the window step turns the valid arrangement {lean}`[2, 1]` into a fact about
{name}`Ranked.window`. -/
theorem window_keeps_second :
    Ranked.window 0 (some 1) [Bag.ofList [1, 2]] [Bag.ofList [2]] :=
  (lawful_window 0 (some 1)).sound (l := [[1, 2]]) (c := [[2, 1]]) (by decide +kernel)

-- `[3, 1]` is not an arrangement of `[1, 2]`, so it is not a valid choice.
example : (window 0 (some 1)).valid [[1, 2]] [[3, 1]] = false := by decide +kernel

-- The order inside a kept group is not a choice: both arrangements show the same result.
example : (window 0 none).shown ((window 0 none).stepWith [[1, 2]] [[1, 2]]) =
    (window 0 none).shown ((window 0 none).stepWith [[1, 2]] [[2, 1]]) := by
  decide +kernel

-- OFFSET 1 and LIMIT 2 cut both groups: the arrangements choose the rows `1` and `4`.
example : (window 1 (some 2)).checkWith neverFails sameRanking [[1, 2], [3, 4]] [[2, 1], [4, 3]]
    [Bag.ofList [1], Bag.ofList [4]] = true := by
  decide +kernel

end Belay.Sqlite.Model.Certificates.WindowExamples
