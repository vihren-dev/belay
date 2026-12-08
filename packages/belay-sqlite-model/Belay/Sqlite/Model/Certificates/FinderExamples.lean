import Belay.Sqlite.Model.Certificates.CertificateExamples
import Belay.Sqlite.Model.Certificates.FinderCombinators

set_option doc.verso true

/-!
# Finders of toy steps

A decoder reads the arrangement of {lit}`concatStep` from its digits. A composed finder searches the
rotations of a list, and a search with a small limit stops at the limit. Each certificate that a
search finds gives a proof that the result is permitted
({name}`Belay.Sqlite.Model.Certificates.Finder.search_found`).
-/

namespace Belay.Sqlite.Model.Certificates.ToySteps

open Belay.Sqlite.Model.Bags Belay.Sqlite.Model.Certificates.Step

/-- The decimal digits of {lit}`n`, at most {lit}`fuel` of them. For a list of rows that are digits,
it reverses {lit}`digits`. -/
def decodeDigits : (fuel : Nat) → Nat → List Nat
  | 0, _ => []
  | fuel + 1, n => if n < 10 then [n] else decodeDigits fuel (n / 10) ++ [n % 10]

/-- The finder of {lit}`concatStep` that reads the arrangement from the digits of the result, at
most one digit for each input row. -/
def concatDecoder : Finder concatStep where
  decode l out := .ofList [(decodeDigits l.length out, ())]
  candidates _ := .nil

example : (concatDecoder.decode [3, 1, 2] 213).toList = [([2, 1, 3], ())] := by decide +kernel

-- The decoder reads one digit for each of 21 input rows.
example : (concatDecoder.decode (List.replicate 21 7) (digits (List.replicate 21 7))).toList =
    [(List.replicate 21 7, ())] := by
  decide +kernel

/-- The decoder finds the certificate of {lean}`213` in one check, so {lean}`213` is permitted. -/
theorem concat_213_permitted : concatStep.Permitted (· == ·) [3, 1, 2] 213 :=
  Finder.search_found concatStep_lawful concatDecoder (fails := fun _ => false) (limit := 1)
    (c := ([2, 1, 3], ())) (by decide +kernel)

/-- The finder of {name}`Step.arrange` with no decoder whose candidates are the rotations of the
input. -/
def rotationFinder : Finder (Step.arrange : Step (List Nat) _ _ _ _) where
  decode _ _ := .nil
  candidates l := .ofList ((List.range l.length).map fun k => l.rotateLeft k)

/-- The composed finder of the chain {lit}`concatStep`. -/
def concatRotations : Finder concatStep :=
  Finder.chain rotationFinder (Finder.default digitsStep) fun _ _ => []

-- The second rotation shows `123`.
example : concatRotations.search (fun _ => false) (· == ·) [3, 1, 2] 123 3 =
    .found ([1, 2, 3], ()) := by
  decide +kernel

-- With a limit of one check, the search stops before the rotation that shows `123`.
example : concatRotations.search (fun _ => false) (· == ·) [3, 1, 2] 123 1 = .stoppedAtLimit := by
  decide +kernel

-- No rotation shows `132`; the result is permitted, but this finder loses its certificate.
example : concatRotations.search (fun _ => false) (· == ·) [3, 1, 2] 132 3 = .exhausted := by
  decide +kernel

/-- The finder of {lit}`pickStep`: each member of the input. -/
def pickFinder : Finder pickStep where
  decode _ out := .ofList [out]
  candidates l := .ofList (if l.isEmpty then [none] else l.map some)

/-- The composed finder of {lit}`distinctStep`: one candidate of each group. -/
def distinctFinder : Finder distinctStep :=
  Finder.chain (Finder.default groupStep) (Finder.each pickFinder fun _ _ => []) fun _ _ => []

example : distinctFinder.search (fun _ => false) (· == ·) [1, 2, 11]
    (Bag.ofList [some 2, some 11]) 5 = .found ((), [some 11, some 2]) := by
  decide +kernel

-- The pair finder decodes both parts of the result.
example : (Finder.pair concatDecoder concatDecoder).search (fun _ => false) (· == ·) [1, 2]
    (12, 21) 1 = .found (([1, 2], ()), ([2, 1], ())) := by
  decide +kernel

/-- The finder of the three independent arrangements: the decoder of each arrangement. -/
def allFinder : Finder allStep :=
  Finder.all Bag.ofList (fun _ : Nat => concatStep) (fun _ => concatDecoder) [0, 1, 2]

-- Each arrangement is decoded from its own number.
example : allFinder.search (fun _ => false) (· == ·) [1, 2] [12, 21, 12] 1 =
    .found [([1, 2], ()), ([2, 1], ()), ([1, 2], ())] := by
  decide +kernel

end Belay.Sqlite.Model.Certificates.ToySteps
