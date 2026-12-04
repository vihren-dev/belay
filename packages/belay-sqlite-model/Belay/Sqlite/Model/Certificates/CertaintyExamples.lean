import Belay.Sqlite.Model.Certificates.TransportExamples
import Belay.Sqlite.Model.Certificates.Arrange
import Belay.Sqlite.Model.Certificates.CertaintyParts
import Belay.Sqlite.Model.Certificates.CertaintyChain

set_option doc.verso true

/-!
# Certainty tests of composed toy steps

The certainty test of the arrangement step is true on a list whose members are all equal. The
combinators give the tests of composed steps, and the kernel evaluates them
({lit}`decide +kernel`). A test that is true gives the one result of the meaning
({name}`Belay.Sqlite.Model.Certificates.CertaintyTest.meaning_eq_sample`).
-/

namespace Belay.Sqlite.Model.Certificates.ToySteps

open Belay.Sqlite.Model.Bags Belay.Sqlite.Model.Certificates.Step

/-- The certainty test of {name}`concatStep`: the test of the arrangement on the input, and the
test of the digits step, which does not choose, on the sample run. -/
def concatTest : CertaintyTest concatStep :=
  CertaintyTest.arrange.chain (CertaintyTest.det ..) lawful_arrange.valid_default
    digitsStep_lawful fun _ => rfl

example : concatTest.test [7, 7] = true := by decide +kernel
example : concatTest.test [1, 2] = false := by decide +kernel

/-- The digits of an arrangement of the bag of {lean}`[7, 7]` are certain: {lean}`77`. Proof: the
test is true, so {name}`CertaintyTest.meaning_eq_sample` gives the result of the sample. -/
theorem concat_certain : concatStep.meaning (Bag.ofList [7, 7]) = pure 77 :=
  concatTest.meaning_eq_sample concatStep_lawful (l := [7, 7]) (by decide +kernel)

-- One choice for each member: true when the test is true on each member.
example : (CertaintyTest.each concatTest).test [[7, 7], [3]] = true := by decide +kernel
example : (CertaintyTest.each concatTest).test [[7, 7], [3, 4]] = false := by decide +kernel

-- Independent steps on one input.
example : (concatTest.pair concatTest).test [5, 5] = true := by decide +kernel
example :
    (CertaintyTest.all Bag.ofList [⟨_, concatTest⟩, ⟨_, concatTest⟩]).test [5, 5] = true := by
  decide +kernel

/-- The certainty test of the block of {name}`onceStep`: each step of the block does not choose. -/
def readTwiceTest (r₀ : List Nat) : CertaintyTest (readTwice r₀) := CertaintyTest.det ..

/-- The certainty test of one arrangement that two values read. -/
def onceTest : CertaintyTest onceStep :=
  CertaintyTest.once CertaintyTest.arrange readTwiceTest
    lawful_arrange.valid_default
    { lawful := fun _ => (lawful_det ..).mpr fun _ => rfl
      form_eq := fun _ _ => rfl
      shown_eq := fun _ _ => rfl
      meaning_eq := fun _ _ => rfl }

example : onceTest.test [4, 4] = true := by decide +kernel
example : onceTest.test [4, 5] = false := by decide +kernel

/-- One arrangement of the bag of {lean}`[4, 4]` read twice is certain: {lean}`(44, 44)`. -/
theorem once_certain : onceStep.meaning (Bag.ofList [4, 4]) = pure (44, 44) :=
  onceTest.meaning_eq_sample onceStep_lawful (l := [4, 4]) (by decide +kernel)

/-- The certainty test of {name}`digitsOf`: the test of the arrangement, through the map of the
output. -/
def digitsTest : CertaintyTest digitsOf := CertaintyTest.arrange.mapOut fun _ => rfl

example : digitsTest.test [3, 3] = true := by decide +kernel
example : digitsTest.test [3, 4] = false := by decide +kernel

/-- The certainty test of {name}`twoCalls`: the test of the pair, through the transport to the
named choices. -/
def twoCallsTest : CertaintyTest twoCalls := (digitsTest.pair digitsTest).transport _ _

example : twoCallsTest.test [6, 6] = true := by decide +kernel
example : twoCallsTest.test [6, 7] = false := by decide +kernel

/-- The certainty test of the first part of an input of two lists. -/
def firstPartTest := digitsTest.through Prod.fst bothForms Prod.fst

/-- The certainty test of the second part of an input of two lists. -/
def secondPartTest := digitsTest.through Prod.snd bothForms Prod.snd

/-- The certainty test of {name}`bothParts`: the tests of the two parts, each through its
projection. -/
def bothPartsTest : CertaintyTest bothParts := firstPartTest.pair secondPartTest

-- Each part reads its own list: here the first part is certain and the second is not.
example : firstPartTest.test ([3, 3], [1, 2]) = true := by decide +kernel
example : secondPartTest.test ([3, 3], [1, 2]) = false := by decide +kernel
example : bothPartsTest.test ([3, 3], [1, 2]) = false := by decide +kernel
example : bothPartsTest.test ([3, 3], [5]) = true := by decide +kernel

end Belay.Sqlite.Model.Certificates.ToySteps
