module

public import Belay.Sqlite.Model.Bags.CollectionLaws
import Belay.Sqlite.Model.Bags.ChoiceLaws
import all Belay.Sqlite.Model.Bags.Window

public section

set_option doc.verso true

/-! Full windows preserve all permitted orders within tied groups. -/

namespace Belay.Sqlite.Model.Bags.Ranked

/-- For any element type with decidable bag equality, two lists of
groups with identical bags in corresponding positions have the same
{name}`windowResults` at zero offset with no limit.
Proof sketch: skip empty leading groups on both sides. Take the whole
first nonempty group and keep every remaining bag. -/
theorem whole_window {α : Type} [DecidableEq (Bag α)] {xs ys : List (List α)}
    (same : xs.map Bag.ofList = ys.map Bag.ofList) :
    windowResults 0 none xs = windowResults 0 none ys := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp_all
  | cons x xs ih =>
    cases ys with
    | nil => simp at same
    | cons y ys =>
      obtain ⟨eq, tail⟩ := List.cons.inj same
      have len := (Bag.ofList_eq_iff.mp eq).length_eq
      rw [windowResults, windowResults]
      by_cases empty : y.length ≤ 0
      · simp [len, empty, ih tail]
      · have other : ¬ x.length ≤ 0 := by rwa [len]
        rw [ite_eq_right other, ite_eq_right empty]
        simp [Bag.subBagsOf_length, eq, tail]

end Belay.Sqlite.Model.Bags.Ranked
