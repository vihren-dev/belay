module

public import Belay.Sqlite.Model.Bags.Arrange
public import Belay.Sqlite.Model.Bags.Choice
public import Belay.Sqlite.Model.Bags.Slice
import Belay.Sqlite.Model.Bags.BagLaws
import Belay.Sqlite.Model.Bags.ChoiceLaws
import all Belay.Sqlite.Model.Bags.Arrange
import all Belay.Sqlite.Model.Bags.Bag
import all Belay.Sqlite.Model.Bags.Choice
import all Belay.Sqlite.Model.Bags.ND
import all Belay.Sqlite.Model.Bags.Slice

public section

set_option doc.verso true

/-! Laws for offset-and-limit list slices. -/

namespace Belay.Sqlite.Model.Bags

variable {α : Type}

/-- For every offset and list, a window without a limit drops just the offset.
Proof sketch: reduce the branch for an absent limit. -/
theorem slice_none (skip : Nat) (items : List α) : slice skip none items = items.drop skip := by rfl

/-- For every offset, limit and list, take the limit after dropping the offset.
Proof sketch: reduce the branch for a present limit. -/
theorem slice_some (skip keep : Nat) (items : List α) :
    slice skip (some keep) items = (items.drop skip).take keep := by rfl

/-- For each window and all lists {lit}`l` and {lit}`m`: if {lit}`l` has at most {lit}`skip` rows, then the slice
of {lit}`l ++ m` is the slice of {lit}`m` with {lit}`skip - l.length` rows skipped.
Proof sketch: OFFSET {lit}`skip` drops all of {lit}`l` and {lit}`skip - l.length` rows of {lit}`m`
({name}`List.drop_append`); the limit then applies to the rest of {lit}`m`. -/
theorem slice_append_of_length_le (skip : Nat) (keep : Option Nat) {l : List α} (m : List α)
    (h : l.length ≤ skip) : slice skip keep (l ++ m) = slice (skip - l.length) keep m := by
  have d : (l ++ m).drop skip = m.drop (skip - l.length) := by
    rw [List.drop_append, List.drop_of_length_le h, List.nil_append]
  cases keep <;> simp only [slice, d]

/-- For each offset {lit}`skip` and all lists {lit}`l` and {lit}`m`: if {lit}`l` has at least {lit}`skip` rows, then
OFFSET {lit}`skip` without LIMIT on {lit}`l ++ m` is the last {lit}`l.length - skip` rows of {lit}`l`, then {lit}`m`.
Proof sketch: OFFSET {lit}`skip` drops rows of {lit}`l` only, and without LIMIT the rest is kept. -/
theorem slice_none_append (skip : Nat) {l : List α} (m : List α) (h : skip ≤ l.length) :
    slice skip none (l ++ m) = (l.drop skip).take (l.length - skip) ++ m := by
  rw [slice, List.drop_append_of_le_length h, List.take_of_length_le (by simp)]

/-- For each offset {lit}`skip`, limit {lit}`k` and all lists {lit}`l` and {lit}`m`: if {lit}`l` has at least {lit}`skip`
rows, then the slice of {lit}`l ++ m` is a slice of {lit}`l` with {lit}`j = min k (l.length - skip)` rows,
then the first {lit}`k - j` rows of {lit}`m`.
Proof sketch: OFFSET {lit}`skip` drops rows of {lit}`l` only. LIMIT {lit}`k` then takes {lit}`j`
rows of the rest of {lit}`l` and {lit}`k - j` rows of {lit}`m` ({name}`List.take_append`). -/
theorem slice_some_append (skip k : Nat) {l : List α} (m : List α) (h : skip ≤ l.length) :
    slice skip (some k) (l ++ m) = (l.drop skip).take (min k (l.length - skip)) ++
      slice 0 (some (k - min k (l.length - skip))) m := by
  simp only [slice, List.drop_append_of_le_length h, List.take_append, List.drop_zero,
    List.length_drop]
  congr 1
  · exact List.take_eq_take_iff.mpr (by simp only [List.length_drop]; omega)
  · congr 1; omega

namespace Bag

/-- For each bag {lit}`g` and all numbers {lit}`skip` and {lit}`j` with {lit}`skip + j ≤ card g`: a list {lit}`l₁` is
an arrangement of a possible result of LIMIT {lit}`j` on {lit}`g` if and only if {lit}`l₁` is the slice of
{lit}`j` rows after {lit}`skip` rows of an arrangement of {lit}`g`.
Proof sketch: from a list {lit}`l₁` of a sub-bag, build an arrangement of {lit}`g` that has {lit}`skip`
other rows, then {lit}`l₁`, then the remaining rows. Conversely, a middle slice of an arrangement
is the start of the arrangement that moves the slice to the front. -/
theorem take_bind_arrange (g : Bag α) (skip j : Nat) (fits : skip + j ≤ g.card)
    (l₁ : List α) :
    (g.take j >>= Bag.arrange) l₁ ↔ ∃ l, g.arrange l ∧ l₁ = (l.drop skip).take j := by
  obtain ⟨l₀, rfl⟩ := exists_ofList g
  simp only [card_ofList] at fits
  constructor
  · rintro ⟨_, ⟨l, hl, rfl⟩, h₁⟩
    have pl := ofList_eq_iff.mp hl
    have p₁ := ofList_eq_iff.mp h₁
    have hlen : l.length = l₀.length := pl.length_eq
    have h1len : l₁.length = j := by rw [p₁.length_eq, List.length_take]; omega
    have hA : ((l.drop j).take skip).length = skip := by simp; omega
    refine ⟨(l.drop j).take skip ++ l₁ ++ (l.drop j).drop skip, ofList_eq_iff.mpr ?_, ?_⟩
    · calc List.Perm ((l.drop j).take skip ++ l₁ ++ (l.drop j).drop skip)
            (l₁ ++ (l.drop j).take skip ++ (l.drop j).drop skip) :=
            List.perm_append_comm.append_right _
          _ = l₁ ++ l.drop j := by rw [List.append_assoc, List.take_append_drop]
          List.Perm _ (l.take j ++ l.drop j) := p₁.append_right _
          _ = l := List.take_append_drop j l
          List.Perm _ l₀ := pl
    · rw [List.append_assoc, List.drop_left' hA, List.take_left' h1len]
  · rintro ⟨l, hl, rfl⟩
    have hlen : l.length = l₀.length := (ofList_eq_iff.mp hl).length_eq
    have hM : ((l.drop skip).take j).length = j := by simp; omega
    refine ⟨ofList ((l.drop skip).take j), (take_apply ..).mpr ⟨(l.drop skip).take j ++
      (l.take skip ++ (l.drop skip).drop j), ofList_eq_iff.mpr ?_, ?_⟩, rfl⟩
    · calc List.Perm ((l.drop skip).take j ++ (l.take skip ++ (l.drop skip).drop j))
            (l.take skip ++ ((l.drop skip).take j ++ (l.drop skip).drop j)) :=
            List.perm_append_comm_assoc _ _ _
          _ = l := by rw [List.take_append_drop, List.take_append_drop]
          List.Perm _ l₀ := ofList_eq_iff.mp hl
    · rw [List.take_left' hM]

end Bag

end Belay.Sqlite.Model.Bags
