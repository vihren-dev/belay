import Belay.Sqlite.Model.Certificates.Chain
import Belay.Sqlite.Model.Certificates.Each
import Belay.Sqlite.Model.Certificates.Pair
import Belay.Sqlite.Model.Certificates.Once
import Belay.Sqlite.Model.Bags.Arrange
import Belay.Sqlite.Model.Bags.GroupBy

set_option doc.verso true

/-!
# Toy steps and their composition

Small steps over lists of natural numbers show each combinator with its law:
- an arrangement of a bag ({lit}`arrangeStep`), and the number whose decimal digits are the rows
  in that arrangement ({lit}`concatStep`), as {lit}`group_concat` reads its arrangement;
- one member of each class of the last digit ({lit}`distinctStep`), as DISTINCT keeps one row of
  each class: a chain of the groups and {name}`Belay.Sqlite.Model.Certificates.Step.each`;
- two independent arrangements ({lit}`pairStep`, {lit}`allStep`) and one arrangement that two
  values read ({lit}`onceStep`).

The Level 1 checks of these steps are in {lit}`CheckExamples`, and their finders in
{lit}`FinderExamples`.
-/

namespace Belay.Sqlite.Model.Certificates.ToySteps

open Belay.Sqlite.Model.Bags Belay.Sqlite.Model.Certificates.Step

/-- The step that chooses an arrangement of a bag: a choice is valid when it is a permutation of
the input list. -/
def arrangeStep : Step (List Nat) (List Nat) (List Nat) (Bag Nat) (List Nat) where
  form := Bag.ofList
  shown := id
  meaning := Bag.arrange
  valid l c := c.isPerm l
  default l := l
  stepWith _ c := c

/-- The arrangement step is lawful: its meaning permits exactly the permutations of the input.
Proof: an arrangement of the bag of a list is a permutation of it ({name}`Bag.arrange_ofList_iff`),
and {name}`List.isPerm_iff` decides it. -/
theorem arrangeStep_lawful : arrangeStep.Lawful where
  meaning_iff l out := by
    show (Bag.ofList l).arrange out ↔ ∃ c, c.isPerm l = true ∧ out = c
    rw [Bag.arrange_ofList_iff]
    exact ⟨fun p => ⟨out, List.isPerm_iff.mpr p, rfl⟩, fun ⟨_, v, e⟩ => e ▸ List.isPerm_iff.mp v⟩
  valid_default l := List.isPerm_iff.mpr (List.Perm.refl l)

/-- The number whose decimal digits are the members of the list, in list order. -/
def digits (l : List Nat) : Nat := l.foldl (fun acc d => acc * 10 + d) 0

/-- The step that reads the digits of an arrangement. It does not choose. -/
def digitsStep : Step (List Nat) Unit Nat (List Nat) Nat :=
  det id id (fun l => pure (digits l)) digits

/-- The digits step is lawful. Proof: {name}`lawful_det`; both forms compute the same digits. -/
theorem digitsStep_lawful : digitsStep.Lawful := (lawful_det ..).mpr fun _ => rfl

/-- An arrangement of a bag and then its digits: a chain. -/
def concatStep : Step (List Nat) (List Nat × Unit) Nat (Bag Nat) Nat :=
  arrangeStep.chain digitsStep

/-- The chain of the arrangement and the digits is lawful. Proof: {name}`lawful_chain`; the
digits step reads the arrangement that the first step shows. -/
theorem concatStep_lawful : concatStep.Lawful :=
  lawful_chain arrangeStep_lawful digitsStep_lawful fun _ => rfl

/-- Two numbers are the same when their last digits are equal. -/
def sameDigit (a b : Nat) : Bool := a % 10 == b % 10

/-- Equality of the last digit is an equivalence. -/
theorem sameDigit_equivalence : Equivalence fun a b => sameDigit a b = true where
  refl _ := by simp [sameDigit]
  symm h := by simp only [sameDigit, beq_iff_eq] at h ⊢; exact h.symm
  trans h₁ h₂ := by simp only [sameDigit, beq_iff_eq] at h₁ h₂ ⊢; exact h₁.trans h₂

/-- The step that groups a bag by the last digit. It does not choose. -/
def groupStep : Step (List Nat) Unit (List (List Nat)) (Bag Nat) (Bag (Bag Nat)) :=
  det Bag.ofList (fun gs => Bag.ofList (gs.map Bag.ofList))
    (fun b => pure (Bag.groupBy sameDigit sameDigit_equivalence b))
    (fun l => (Bag.firstOfEach sameDigit l).map fun r => l.filter (sameDigit r))

/-- The grouping step is lawful. Proof: {name}`lawful_det`; the groups of the bag of a list are
the bags of the groups of the list ({name}`Bag.groupBy_ofList`). -/
theorem groupStep_lawful : groupStep.Lawful :=
  (lawful_det ..).mpr fun l => by simp [Bag.groupBy_ofList, Function.comp_def]

/-- The step that keeps one member of a bag, or none of an empty bag. -/
def pickStep : Step (List Nat) (Option Nat) (Option Nat) (Bag Nat) (Option Nat) where
  form := Bag.ofList
  shown := id
  meaning b
    | none => b = Bag.ofList []
    | some a => a ∈ b
  valid l
    | none => l.isEmpty
    | some a => l.contains a
  default l := l.head?
  stepWith _ c := c

/-- The step that keeps one member is lawful. Proof: a choice is valid exactly when the meaning
permits it, for each case of the choice; the default is the first member, or none. -/
theorem pickStep_lawful : pickStep.Lawful where
  meaning_iff l out := by
    refine ⟨fun m => ⟨out, ?_, rfl⟩, fun ⟨c, v, e⟩ => e ▸ ?_⟩
    · cases out with
      | none => simpa [pickStep, Bag.ofList_eq_iff] using m
      | some a => simpa [pickStep] using m
    · cases c with
      | none => simpa [pickStep, Bag.ofList_eq_iff] using v
      | some a => simpa [pickStep] using v
  valid_default l := by cases l <;> simp [pickStep]

/-- One member of each class of the last digit: the groups, and then one choice for each group. -/
def distinctStep :
    Step (List Nat) (Unit × List (Option Nat)) (List (Option Nat)) (Bag Nat) (Bag (Option Nat)) :=
  groupStep.chain pickStep.each

/-- The step that keeps one member of each class is lawful. Proof: {name}`lawful_chain` of the
grouping step and {name}`lawful_each` of the step that keeps one member. -/
theorem distinctStep_lawful : distinctStep.Lawful :=
  lawful_chain groupStep_lawful (lawful_each pickStep_lawful) fun _ => rfl

/-- Two digit numbers of independent arrangements of one bag. -/
def pairStep := concatStep.pair concatStep

/-- The pair of independent arrangements is lawful. Proof: {name}`lawful_pair`. -/
theorem pairStep_lawful : pairStep.Lawful :=
  lawful_pair concatStep_lawful concatStep_lawful fun _ => rfl

/-- Three digit numbers of independent arrangements of one bag. -/
def allStep := Step.all Bag.ofList [concatStep, concatStep, concatStep]

/-- The three independent arrangements are lawful. Proof: {name}`lawful_all`. -/
theorem allStep_lawful : allStep.Lawful :=
  lawful_all Bag.ofList _ fun s hs => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl <;> exact ⟨concatStep_lawful, fun _ => rfl⟩

/-- The block that reads the chosen arrangement {lit}`r₀` twice: its digits in order and in reverse
order. -/
def readTwice (r₀ : List Nat) : Step (List Nat) Unit (Nat × Nat) (Bag Nat) (Nat × Nat) :=
  det Bag.ofList id (fun _ => pure (digits r₀, digits r₀.reverse))
    fun _ => (digits r₀, digits r₀.reverse)

/-- One arrangement, chosen once, and read by both values of the block. -/
def onceStep : Step (List Nat) (List Nat × Unit) (Nat × Nat) (Bag Nat) (Nat × Nat) :=
  once arrangeStep id (fun t₀ _ => pure (digits t₀, digits t₀.reverse)) readTwice

/-- The arrangement that is chosen once and read twice is lawful. Proof: {name}`lawful_once`;
each step of the block is lawful by {name}`lawful_det`. -/
theorem onceStep_lawful : onceStep.Lawful :=
  lawful_once arrangeStep_lawful
    { lawful := fun _ => (lawful_det ..).mpr fun _ => rfl
      form_eq := fun _ _ => rfl
      shown_eq := fun _ _ => rfl
      meaning_eq := fun _ _ => rfl }

end Belay.Sqlite.Model.Certificates.ToySteps
