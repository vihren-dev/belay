import Belay.Sqlite.Model.Certificates.Each
import Belay.Sqlite.Model.Certificates.Certainty
import Belay.Sqlite.Model.Certificates.Chain
import Belay.Sqlite.Model.Bags.Arrange

set_option doc.verso true

/-!
# The step that chooses an arrangement

{lit}`Step.arrange` chooses an arrangement of the rows of a bag: the choice that a list function
that reads an order needs, for example an aggregate such as {lit}`group_concat`, DISTINCT before
it keeps the first row of each class, or the cut of a tie group by LIMIT. A choice is valid when
it is a permutation of the input list, and the default choice is the input list as it is.
-/

namespace Belay.Sqlite.Model.Certificates

open Belay.Sqlite.Model.Bags

variable {α : Type} [BEq α]

namespace Step

/-- The step that chooses an arrangement of a bag. Its input is a list of the rows, its choice
and its run are the arrangement, and its meaning is {name}`Bag.arrange`. A choice is valid when
it is a permutation of the input ({name}`List.isPerm`). Chain it with a step that reads the
arrangement ({name}`chain`). -/
def arrange : Step (List α) (List α) (List α) (Bag α) (List α) where
  form := Bag.ofList
  shown := id
  meaning := Bag.arrange
  valid l c := c.isPerm l
  default l := l
  stepWith _ c := c

/-- For each row type whose Boolean equality agrees with equality ({name}`LawfulBEq`), the step
that chooses an arrangement is lawful: for each list {lit}`l`, the meaning of the bag of {lit}`l`
permits exactly the permutations of {lit}`l`, and {lit}`l` is a permutation of itself.
Proof sketch: an arrangement of the bag of a list is a permutation of the list
({name}`Bag.arrange_ofList_iff`), and {name}`List.isPerm_iff` decides it. -/
theorem lawful_arrange [LawfulBEq α] :
    (arrange : Step (List α) (List α) (List α) (Bag α) (List α)).Lawful where
  meaning_iff l out := by
    show (Bag.ofList l).arrange out ↔ ∃ c, c.isPerm l = true ∧ out = c
    rw [Bag.arrange_ofList_iff]
    exact ⟨fun p => ⟨out, List.isPerm_iff.mpr p, rfl⟩, fun ⟨_, v, e⟩ => e ▸ List.isPerm_iff.mp v⟩
  valid_default l := List.isPerm_iff.mpr (List.Perm.refl l)

/-- For each row type whose Boolean equality agrees with equality ({name}`LawfulBEq`), and all
lists of lists {lit}`gs` and {lit}`cs`: {lit}`cs` are valid arrangements of
{lit}`gs` in list order ({name}`validEach` of {name}`arrange`) if and only if the bags of the
members of {lit}`cs` are the bags of the members of {lit}`gs`, in order. Both say that the lists
have the same length and that each member of {lit}`cs` is a permutation of its member of
{lit}`gs`.
Proof sketch: induction on {lit}`gs`, with {name}`List.isPerm_iff` and {name}`Bag.ofList_eq_iff`
for each member. -/
theorem validEach_arrange_iff [LawfulBEq α] : ∀ gs cs : List (List α),
    (arrange : Step (List α) (List α) (List α) (Bag α) (List α)).validEach gs cs = true ↔
      cs.map Bag.ofList = gs.map Bag.ofList
  | [], [] => by simp [validEach]
  | [], _ :: _ => by simp [validEach]
  | _ :: _, [] => by simp [validEach]
  | g :: gs, c :: cs => by
    simp only [validEach, Bool.and_eq_true, validEach_arrange_iff gs cs, List.map_cons,
      List.cons.injEq, Bag.ofList_eq_iff]
    show c.isPerm g = true ∧ _ ↔ _
    rw [List.isPerm_iff]

/-- Whether all members of a list are equal: then each arrangement of the list is the list. -/
def allEqual : List α → Bool
  | [] => true
  | a :: rest => rest.all (· == a)

/-- For each row type whose Boolean equality agrees with equality ({name}`LawfulBEq`), each list
{lit}`l` whose members are all equal under it ({name}`allEqual`) and each permutation {lit}`c` of
{lit}`l`: {lit}`c` is {lit}`l`.
Proof sketch: each member of {lit}`c` is a member of {lit}`l`, so both lists are the same number of
copies of the first member of {lit}`l` ({name}`List.eq_replicate_iff`). -/
theorem eq_of_perm_of_allEqual [LawfulBEq α] {l c : List α} (h : allEqual l = true)
    (p : c.Perm l) : c = l := by
  match l, h with
  | [], _ => exact List.Perm.nil_eq p.symm |>.symm
  | a :: rest, h =>
    have same : ∀ b ∈ a :: rest, b = a := fun b hb => by
      rcases List.mem_cons.mp hb with rfl | hb
      · rfl
      · simpa using List.all_eq_true.mp h b hb
    exact (List.eq_replicate_iff.mpr ⟨p.length_eq, fun b hb => same b (p.mem_iff.mp hb)⟩).trans
      (List.eq_replicate_iff.mpr ⟨rfl, same⟩).symm

end Step

/-- The certainty test of {name}`Step.arrange`: true on a list whose members are all equal
({name}`Step.allEqual`), for example a list with at most one member. Then the list is its only
arrangement. -/
def CertaintyTest.arrange [LawfulBEq α] :
    CertaintyTest (Step.arrange : Step (List α) (List α) (List α) (Bag α) (List α)) where
  test := Step.allEqual
  same_result l ht c₁ c₂ v₁ v₂ := by
    show c₁ = c₂
    rw [Step.eq_of_perm_of_allEqual ht (List.isPerm_iff.mp v₁),
      Step.eq_of_perm_of_allEqual ht (List.isPerm_iff.mp v₂)]

end Belay.Sqlite.Model.Certificates
