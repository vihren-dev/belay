module

public import Belay.Sqlite.Model.Bags.Canonical
import Belay.Sqlite.Model.Bags.Algebra
import Belay.Sqlite.Model.Bags.BagLaws
import Belay.Sqlite.Model.Bags.CanonicalGroupLaws
import Belay.Sqlite.Model.Bags.CanonicalUnique
import Belay.Sqlite.Model.Bags.RankedLaws
import all Belay.Sqlite.Model.Bags.Arrange
import all Belay.Sqlite.Model.Bags.Bag
import all Belay.Sqlite.Model.Bags.Canonical
import all Belay.Sqlite.Model.Bags.ND
import all Belay.Sqlite.Model.Bags.Ranked

public section

set_option doc.verso true

/-!
# Laws of the canonical form

The canonical form keeps the rows of a ranking and is its own canonical form, and it has no group
exactly when the ranking has no row. These laws follow from the uniqueness of the canonical form
({lit}`eq_of_arrange_eq_of_canonical`, in `Bags.CanonicalUnique`).
-/

namespace Belay.Sqlite.Model.Bags

namespace Ranked
variable {α : Type}

/-- For every element type with decidable equality, the empty ranking is its own
canonical form. Proof sketch: flatMap on an empty list returns an empty list. -/
theorem canon_nil [DecidableEq α] : canon ([] : Ranked α) = [] := by rfl

/-- For each ranking {lit}`r` of a type with decidable equality: the canonical form of the
canonical form of {lit}`r` is the canonical form of {lit}`r`.
Proof sketch: both are in canonical form and permit the lists of {lit}`r` ({name}`arrange_canon`),
so they are equal ({name}`eq_of_arrange_eq_of_canonical`). -/
theorem canon_canon [DecidableEq α] (r : Ranked α) : r.canon.canon = r.canon :=
  eq_of_arrange_eq_of_canonical _ _ (canon_canonical _) (canon_canonical _)
    (by rw [arrange_canon, arrange_canon])

/-- For each ranking {lit}`r` of a type with decidable equality: the bag of all rows of the
canonical form of {lit}`r` is the bag of all rows of {lit}`r`.
Proof sketch: both are the bag of a list that {lit}`r` permits ({name}`arrange_toBag`,
{name}`arrange_canon`). -/
theorem toBag_canon [DecidableEq α] (r : Ranked α) : r.canon.toBag = r.toBag := by
  obtain ⟨l, h⟩ := arrange_nonempty r
  have h' : r.canon.arrange l := by rw [arrange_canon]; exact h
  exact ((Bag.arrange_apply _ _).mp (arrange_toBag h')).symm.trans
    ((Bag.arrange_apply _ _).mp (arrange_toBag h))

/-- For each ranking {lit}`r` of a type with decidable equality: the canonical form of {lit}`r` has
no groups exactly when {lit}`r` has no rows.
Proof sketch: the two rankings have the same rows ({name}`toBag_canon`), and each group of a
canonical form has a row ({name}`GroupCanonical.card_pos`). -/
theorem canon_eq_nil_iff [DecidableEq α] (r : Ranked α) : r.canon = [] ↔ r.toBag.card = 0 := by
  rw [← toBag_canon r]
  constructor
  · intro empty
    rw [empty]
    rfl
  · intro none
    cases canonical : r.canon with
    | nil => rfl
    | cons g gs =>
      have positive := GroupCanonical.card_pos (canon_canonical r g (by rw [canonical]; exact List.mem_cons_self))
      rw [canonical] at none
      simp only [toBag, List.foldr_cons, Bag.card_append] at none
      omega

/-- A single group retains the bag of its rows.
Proof sketch: the fold appends only the empty list to the group. -/
theorem toBag_oneGroup (rows : List α) : toBag [Bag.ofList rows] = Bag.ofList rows := by
  simp only [toBag, List.foldr_cons, List.foldr_nil, Bag.ofList_append, List.append_nil]

end Ranked

end Belay.Sqlite.Model.Bags
