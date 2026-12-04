import Belay.Sqlite.Model.Certificates.FinderExamples

set_option doc.verso true

/-!
# The finder of a choice made once

The step {lit}`prefixOnceStep` chooses an arrangement once, and its block chooses a prefix of the
chosen arrangement and shows its digits. The valid prefixes depend on the chosen arrangement, and
so do the proposals of the finder of the block. The file name begins with {lit}`Finder` because
the file imports finders.
-/

namespace Belay.Sqlite.Model.Certificates.ToySteps

open Belay.Sqlite.Model.Bags Belay.Sqlite.Model.Certificates.Step

/-- The digits of the prefixes of the arrangement {lit}`r₀`: the meaning of the block. -/
def prefixDigits (r₀ : List Nat) : ND Nat := fun n => ∃ k, k ≤ r₀.length ∧ n = digits (r₀.take k)

/-- The block of the chosen arrangement {lit}`r₀`: its choice is the length {lit}`k` of a prefix of
{lit}`r₀`, valid when {lit}`k` is at most the length of {lit}`r₀`, and its run is the digits of the
prefix. -/
def prefixBlock (r₀ : List Nat) : Step (List Nat) Nat Nat (Bag Nat) Nat where
  form := Bag.ofList
  shown := id
  meaning _ := prefixDigits r₀
  valid _ k := decide (k ≤ r₀.length)
  default _ := 0
  stepWith _ k := digits (r₀.take k)

/-- An arrangement chosen once, and the digits of a prefix of it. -/
def prefixOnceStep : Step (List Nat) (List Nat × Nat) Nat (Bag Nat) Nat :=
  once Step.arrange id (fun t₀ _ => prefixDigits t₀) prefixBlock

/-- The arrangement and its prefix are lawful: on each input, the meaning permits a result
exactly when a valid arrangement and a valid prefix length give it, and the default choice is
valid. Proof: {name}`lawful_once`; for each arrangement, the law of the block is the definition of
{name}`prefixDigits`, and the length {lean}`0` is valid. -/
theorem prefixOnceStep_lawful : prefixOnceStep.Lawful :=
  lawful_once lawful_arrange
    { lawful := fun r₀ =>
        { meaning_iff := fun _ _ => by
            simp only [prefixBlock, prefixDigits, id, decide_eq_true_eq]
          valid_default := fun _ => by simp [prefixBlock] }
      form_eq := fun _ _ => rfl
      shown_eq := fun _ _ => rfl
      meaning_eq := fun _ _ => rfl }

/-- The finder of the block of {lit}`r₀`: its decoder gives the lengths of the prefixes of
{lit}`r₀` whose digits are the result, and its candidates are all lengths. -/
def prefixFinder (r₀ : List Nat) : Finder (prefixBlock r₀) where
  decode _ out := .ofList ((List.range (r₀.length + 1)).filter fun k => digits (r₀.take k) == out)
  candidates _ := .ofList (List.range (r₀.length + 1))

/-- The finder of the step: the rotations of the input, and for each rotation the finder of its
block. -/
def prefixOnceFinder : Finder prefixOnceStep :=
  Finder.once rotationFinder prefixFinder fun _ _ => []

-- Only the rotation `[3, 1, 2]` has a prefix with the digits `31`; the decoder of its block finds
-- the length 2 in the first check.
example : prefixOnceFinder.search (fun _ => false) (· == ·) [1, 2, 3] 31 1 =
    .found ([3, 1, 2], 2) := by
  decide +kernel

/-- The digits {lean}`31` of a prefix of an arrangement of {lean}`[1, 2, 3]` are permitted. -/
theorem prefix_31_permitted : prefixOnceStep.Permitted (· == ·) [1, 2, 3] 31 :=
  Finder.search_found prefixOnceStep_lawful prefixOnceFinder (fails := fun _ => false) (limit := 1)
    (c := ([3, 1, 2], 2)) (by decide +kernel)

end Belay.Sqlite.Model.Certificates.ToySteps
