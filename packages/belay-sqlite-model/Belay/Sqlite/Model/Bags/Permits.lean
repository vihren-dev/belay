module

public import Belay.Sqlite.Model.Bags.Ranked
import all Belay.Sqlite.Model.Bags.Bag
import all Belay.Sqlite.Model.Bags.Ranked

public section

set_option doc.verso true

/-!
# The decision whether ranked rows permit a list

{name}`Belay.Sqlite.Model.Bags.Ranked.arrange` gives the lists in which SQLite may produce ranked
rows. {lit}`permits` decides, for one list, whether it is one of them: the list starts with an
arrangement of the first group, and the rest is a list of the other groups.
-/

namespace Belay.Sqlite.Model.Bags

namespace Ranked
variable {α : Type} [DecidableEq α]

/-- Whether the ranked rows {lit}`r` permit the list {lit}`l`: for each group in order, the next
rows of {lit}`l`, as many as the group has, are the bag of the group, and no row is left. For
example, {lit}`[{1, 2}, {3}]` permits {lit}`[2, 1, 3]` and not {lit}`[1, 3, 2]`. -/
def permits : Ranked α → List α → Bool
  | [], l => l.isEmpty
  | g :: gs, l => decide (Bag.ofList (l.take g.card) = g) && permits gs (l.drop g.card)

/-- For each type of rows with decidable equality, all ranked rows {lit}`r` and lists {lit}`l`:
{name}`permits` of {lit}`r` and {lit}`l` is true if and only if {lit}`r` permits {lit}`l` ({name}`arrange`).
Proof sketch: induction on {lit}`r`. A list that the groups permit starts with an arrangement of
the first group, which has as many rows as the group, so it is the first rows of the list. -/
theorem permits_iff (r : Ranked α) (l : List α) : permits r l = true ↔ r.arrange l := by
  induction r generalizing l with
  | nil => simp [permits, List.isEmpty_iff]
  | cons g gs ih =>
    simp only [permits, Bool.and_eq_true, decide_eq_true_eq, ih, arrange_cons_apply, Bag.arrange_apply]
    constructor
    · rintro ⟨first, rest⟩
      exact ⟨_, first, _, rest, (List.take_append_drop _ l).symm⟩
    · rintro ⟨l₁, rfl, l₂, rest, rfl⟩
      have len : (Bag.ofList l₁).card = l₁.length := by rfl
      simp only [len, List.take_left', List.drop_left', rest, and_true]

/-- Whether ranked rows permit a list is decidable when equality of rows is: by
{name}`permits`. -/
instance (r : Ranked α) (l : List α) : Decidable (r.arrange l) :=
  decidable_of_iff _ (permits_iff r l)

end Ranked

end Belay.Sqlite.Model.Bags
