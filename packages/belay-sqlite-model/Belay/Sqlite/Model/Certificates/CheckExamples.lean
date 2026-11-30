import Belay.Sqlite.Model.Certificates.CertificateExamples
import Belay.Sqlite.Model.Certificates.Check

set_option doc.verso true

/-!
# The Level 1 check on toy steps

The kernel evaluates the check with a certificate ({lit}`decide +kernel`). A check that is true
gives a proof that the result is permitted
({name}`Belay.Sqlite.Model.Certificates.Step.checkWith_sound`). A check that is false says only that
this certificate does not show the result. -/

namespace Belay.Sqlite.Model.Certificates.ToySteps

open Belay.Sqlite.Model.Bags Belay.Sqlite.Model.Certificates.Step

/-- No run of the toy steps fails. -/
def neverFails {R : Type} (_ : R) : Bool := false

-- The arrangement `[2, 1]` shows `21`, so the check accepts it.
example : concatStep.checkWith neverFails (· == ·) [1, 2] ([2, 1], ()) 21 = true := by
  decide +kernel

-- The choice `[3, 1]` is not an arrangement of `[1, 2]`, so the check rejects it.
example : concatStep.checkWith neverFails (· == ·) [1, 2] ([3, 1], ()) 31 = false := by
  decide +kernel

-- A run that fails is rejected, also when it shows the result.
example : concatStep.checkWith (fun n => decide (20 < n)) (· == ·) [1, 2] ([2, 1], ()) 21 =
    false := by
  decide +kernel

/-- The bag that keeps {lean}`11` of the class of the last digit {lean}`1` is permitted. -/
theorem distinct_permitted :
    distinctStep.Permitted (· == ·) [1, 2, 11] (Bag.ofList [some 2, some 11]) :=
  checkWith_sound distinctStep_lawful (fails := neverFails) (c := ((), [some 11, some 2]))
    (by decide +kernel)

-- Two members of one class are not one member of each class.
example : distinctStep.checkWith neverFails (· == ·) [1, 2, 11] ((), [some 1, some 11])
    (Bag.ofList [some 1, some 11]) = false := by
  decide +kernel

-- Independent arrangements can show different orders.
example : pairStep.checkWith neverFails (· == ·) [1, 2] (([1, 2], ()), ([2, 1], ())) (12, 21) =
    true := by
  decide +kernel

example : allStep.checkWith neverFails (· == ·) [1, 2] [([1, 2], ()), ([2, 1], ()), ([1, 2], ())]
    [12, 21, 12] = true := by
  decide +kernel

-- One arrangement read twice shows its digits in order and in reverse order.
example : onceStep.checkWith neverFails (· == ·) [1, 2] ([2, 1], ()) (21, 12) = true := by
  decide +kernel

-- With one arrangement, both values cannot show the same order of two different rows.
example : onceStep.checkWith neverFails (· == ·) [1, 2] ([1, 2], ()) (12, 12) = false := by
  decide +kernel

end Belay.Sqlite.Model.Certificates.ToySteps
