module

public import Belay.Sqlite.Model.Bags.Sample
import all Belay.Sqlite.Model.Bags.Bag
import all Belay.Sqlite.Model.Bags.Sample

public section

set_option doc.verso true

/-! Laws for stable sorting, canonical sampling, and sample-based bag equality. -/

namespace Belay.Sqlite.Model.Bags

variable {α : Type}

namespace Bag

/-- For each sort order {lit}`o` and list {lit}`l`: the sample of the bag of {lit}`l` is the sort of {lit}`l`. -/
@[simp] theorem sample_ofList (o : SortOrder α) (l : List α) :
    (ofList l).sample o = stableSort o.le l := by rfl

end Bag

end Belay.Sqlite.Model.Bags

namespace Belay.Sqlite.Model.Resolved

/-- For every order that holds between any two items, inserting an item puts it at the end of the list. Proof
sketch: induction on the list; each leading item is at most the new item. -/
theorem insertStable_of_total {α : Type} (le : α → α → Bool) (always : ∀ a b, le a b = true) (item : α) :
    ∀ items : List α, Bags.insertStable le item items = items ++ [item]
  | [] => by rfl
  | head :: tail => by simp [Bags.insertStable, always, insertStable_of_total le always item tail]

/-- For every order that holds between any two items, the stable sort keeps the list as it is. Proof sketch:
each step of the fold appends the next item ({name}`insertStable_of_total`). -/
theorem stableSort_of_total {α : Type} (le : α → α → Bool) (always : ∀ a b, le a b = true) (items : List α) :
    Bags.stableSort le items = items := by
  have step : ∀ (sorted items : List α), items.foldl (fun sorted item => Bags.insertStable le item sorted) sorted =
      sorted ++ items := by
    intro sorted items
    induction items generalizing sorted with
    | nil => simp
    | cons head tail ih => rw [List.foldl_cons, insertStable_of_total le always, ih, List.append_assoc,
        List.singleton_append]
  simpa [Bags.stableSort] using step [] items

end Belay.Sqlite.Model.Resolved
