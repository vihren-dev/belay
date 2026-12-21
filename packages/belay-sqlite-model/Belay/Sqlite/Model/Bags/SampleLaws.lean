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

namespace Belay.Sqlite.Model

/-- For every map, comparisons and predicate: if the comparison {lit}`after` of the mapped items equals
the comparison {lit}`before` of the old items for all items with the predicate, then inserting a mapped
item that has the predicate into a mapped list of items with the predicate is the mapped insertion
({name}`Bags.insertStable`). In plain words, mapping commutes with stable insertion when the comparisons
agree. Proof sketch: induction on the list; each comparison takes the same branch. -/
theorem insertStable_map {α β : Type} (predicate : α → Prop)
    (map : α → β) (before : α → α → Bool) (after : β → β → Bool)
    (same : ∀ a, predicate a → ∀ b, predicate b → after (map a) (map b) = before a b)
    (item : α) (itemOk : predicate item) (items : List α)
    (itemsOk : ∀ entry ∈ items, predicate entry) :
    Bags.insertStable after (map item) (items.map map) = (Bags.insertStable before item items).map map := by
  induction items with
  | nil => rfl
  | cons head tail ih =>
    simp only [List.map_cons, Bags.insertStable]
    rw [same head (itemsOk head (by simp)) item itemOk]
    split
    · simp only [List.map_cons]
      rw [ih (fun entry member => itemsOk entry (by simp [member]))]
    · rfl

/-- For every map, comparisons and predicate: if the comparison of the mapped items equals the comparison
of the old items for all items with the predicate, then the stable sort ({name}`Bags.stableSort`) of the mapped
list of items with the predicate is the mapped stable sort. In plain words, sorting and mapping commute
when the map keeps the order. No order of the supplied list is assumed. Proof sketch: stable insertion keeps
the predicate by its permutation law ({name}`Bags.insertStable_perm`), so induction on the fold transports every
step by {name}`insertStable_map`. -/
theorem stableSort_map {α β : Type} (predicate : α → Prop)
    (map : α → β) (before : α → α → Bool) (after : β → β → Bool)
    (same : ∀ a, predicate a → ∀ b, predicate b → after (map a) (map b) = before a b)
    (items : List α) (itemsOk : ∀ item ∈ items, predicate item) :
    Bags.stableSort after (items.map map) = (Bags.stableSort before items).map map := by
  have fold : ∀ (remaining sorted : List α),
      (∀ item ∈ remaining, predicate item) → (∀ item ∈ sorted, predicate item) →
      (remaining.map map).foldl (fun rows row => Bags.insertStable after row rows) (sorted.map map) =
        (remaining.foldl (fun rows row => Bags.insertStable before row rows) sorted).map map := by
    intro remaining
    induction remaining with
    | nil => intro sorted _ _; rfl
    | cons head tail ih =>
      intro sorted remainingOk sortedOk
      simp only [List.map_cons, List.foldl_cons]
      rw [insertStable_map predicate map before after same head (remainingOk head (by simp)) sorted sortedOk]
      apply ih _ (fun item member => remainingOk item (by simp [member]))
      intro item member
      rcases List.mem_cons.mp ((Bags.insertStable_perm before head sorted).mem_iff.mp member) with equal | old
      · subst item; exact remainingOk head (by simp)
      · exact sortedOk item old
  exact fold items [] itemsOk (by simp)

end Belay.Sqlite.Model
