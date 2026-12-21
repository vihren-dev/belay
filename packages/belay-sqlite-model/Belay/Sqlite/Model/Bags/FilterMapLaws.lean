module

public import Belay.Sqlite.Model.Bags.Append
public import Belay.Sqlite.Model.Bags.FilterMap
import Belay.Sqlite.Model.Bags.BagLaws
import all Belay.Sqlite.Model.Bags.Bag
import all Belay.Sqlite.Model.Bags.FilterMap

public section

set_option doc.verso true

/-! Laws for filtering and mapping bags in a single pass. -/

namespace Belay.Sqlite.Model.Bags

namespace Bag
variable {α β γ : Type}

/-- For each function {lit}`f` and list {lit}`l`: {name}`filterMap` of the bag of {lit}`l` is
the bag of {name}`List.filterMap` of {lit}`l`.
Proof sketch: by definition. -/
@[simp] theorem filterMap_ofList (f : α → Option β) (l : List α) :
    filterMap f (ofList l) = ofList (l.filterMap f) := by rfl

/-- For each function {lit}`f`, bag {lit}`b` and value {lit}`y`: {lit}`y` is a row of
{lit}`filterMap f b` if and only if a row {lit}`a` of {lit}`b` exists with
{lit}`f a = some y`.
Proof sketch: on the bag of a list, {name}`List.mem_filterMap`. -/
theorem mem_filterMap (f : α → Option β) (b : Bag α) (y : β) :
    y ∈ filterMap f b ↔ ∃ a ∈ b, f a = some y := by
  induction b using induction_on with
  | of_list l => exact List.mem_filterMap

/-- For each function {lit}`f` and bag {lit}`b`: {lit}`filterMap f b` has at most as many rows as
{lit}`b`. -/
theorem card_filterMap_le (f : α → Option β) (b : Bag α) : (filterMap f b).card ≤ b.card := by
  induction b using induction_on with
  | of_list l => exact List.length_filterMap_le f l

/-- For each function {lit}`f` and bag {lit}`b`: {name}`filterMap` of a function that drops no
row is the map of the function.
Proof sketch: on the bag of a list, {name}`List.filterMap_eq_map'`. -/
theorem filterMap_some (f : α → β) (b : Bag α) :
    filterMap (fun a => some (f a)) b = map f b := by
  induction b using induction_on with
  | of_list l => simp [List.filterMap_eq_map']

/-- For each condition {lit}`p` and bag {lit}`b`: {name}`filterMap` of the function that keeps a
row when {lit}`p` is true ({name}`Option.guard`) is the filter of {lit}`p`.
Proof sketch: on the bag of a list, {name}`List.filterMap_eq_filter`. -/
theorem filterMap_guard (p : α → Bool) (b : Bag α) :
    filterMap (Option.guard p) b = filter p b := by
  induction b using induction_on with
  | of_list l => simp only [filterMap_ofList, filter_ofList, ← List.filterMap_eq_filter]

/-- For all functions {lit}`f` and {lit}`g` and each bag {lit}`b`: {lit}`filterMap g` after
{lit}`filterMap f` is one {name}`filterMap` of the function that applies {lit}`g` to the value of
{lit}`f`, if {lit}`f` gives one ({name}`Option.bind`).
Proof sketch: on the bag of a list, {name}`List.filterMap_filterMap`. -/
theorem filterMap_filterMap (f : α → Option β) (g : β → Option γ) (b : Bag α) :
    filterMap g (filterMap f b) = filterMap (fun a => (f a).bind g) b := by
  induction b using induction_on with
  | of_list l => simp [List.filterMap_filterMap]

/-- For all functions {lit}`f` and {lit}`g` and each bag {lit}`b`: the map of {lit}`g` after
{lit}`filterMap f` is one {name}`filterMap` of the function that maps the value of {lit}`f` with
{lit}`g` ({name}`Option.map`).
Proof sketch: on the bag of a list, {name}`List.map_filterMap`. -/
theorem map_filterMap (f : α → Option β) (g : β → γ) (b : Bag α) :
    map g (filterMap f b) = filterMap (fun a => (f a).map g) b := by
  induction b using induction_on with
  | of_list l => simp [List.map_filterMap]

/-- For all functions {lit}`f` and {lit}`g` and each bag {lit}`b`: {lit}`filterMap g` after the map
of {lit}`f` is {name}`filterMap` of the composition.
Proof sketch: on the bag of a list, {name}`List.filterMap_map`. -/
theorem filterMap_map (f : α → β) (g : β → Option γ) (b : Bag α) :
    filterMap g (map f b) = filterMap (g ∘ f) b := by
  induction b using induction_on with
  | of_list l => simp [List.filterMap_map]

/-- For each condition {lit}`p`, function {lit}`f` and bag {lit}`b`: {lit}`filterMap f` after the
filter of {lit}`p` is {name}`filterMap` of the function that gives {lit}`none` where {lit}`p` is
false and {lit}`f a` where it is true.
Proof sketch: on the bag of a list, {name}`List.filterMap_filter`. -/
theorem filterMap_filter (p : α → Bool) (f : α → Option β) (b : Bag α) :
    filterMap f (filter p b) = filterMap (fun a => if p a then f a else none) b := by
  induction b using induction_on with
  | of_list l => simp [List.filterMap_filter]

/-- For each function {lit}`f`, condition {lit}`p` and bag {lit}`b`: the filter of {lit}`p` after
{lit}`filterMap f` is {name}`filterMap` of the function that keeps the value of {lit}`f` only
where {lit}`p` is true for it ({name}`Option.filter`).
Proof sketch: on the bag of a list, {name}`List.filter_filterMap`. -/
theorem filter_filterMap (f : α → Option β) (p : β → Bool) (b : Bag α) :
    filter p (filterMap f b) = filterMap (fun a => (f a).filter p) b := by
  induction b using induction_on with
  | of_list l => simp [List.filter_filterMap]

/-- For each function {lit}`f` and all bags {lit}`b` and {lit}`c`: {name}`filterMap` of the union
of {lit}`b` and {lit}`c` (UNION ALL) is the union of the two results.
Proof sketch: on the bags of two lists, {name}`List.filterMap_append`. -/
theorem filterMap_append (f : α → Option β) (b c : Bag α) :
    filterMap f (b ++ c) = filterMap f b ++ filterMap f c := by
  induction b using induction_on with
  | of_list l =>
    induction c using induction_on with
    | of_list m => simp [List.filterMap_append]

end Bag

end Belay.Sqlite.Model.Bags

namespace Belay.Sqlite.Model

/-- For every function, items and outputs: if mapping the items in {name}`Option` gives the outputs,
each output is the result of some item. Proof sketch: induction on the items. -/
theorem mapM_option_mem {α β} (function : α → Option β) :
    ∀ (items : List α) (outs : List β), items.mapM function = some outs →
      ∀ out ∈ outs, ∃ item ∈ items, function item = some out
  | [], outs, done, out, member => by
    simp [List.mapM_nil] at done
    subst done
    simp at member
  | item :: rest, outs, done, out, member => by
    simp only [List.mapM_cons] at done
    cases head : function item with
    | none => simp [head] at done
    | some first =>
      cases tail : rest.mapM function with
      | none => simp [head, tail] at done
      | some others =>
        simp only [head, tail] at done
        change some (first :: others) = some outs at done
        cases done
        rcases List.mem_cons.mp member with rfl | inRest
        · exact ⟨item, by simp, head⟩
        · obtain ⟨found, inItems, eq⟩ := mapM_option_mem function rest others tail out inRest
          exact ⟨found, by simp [inItems], eq⟩

end Belay.Sqlite.Model

namespace Belay.Sqlite.Model.Resolved

/-- For every two lists, a position past the first list and a default, the cell of the joined list at the position
shifted by the length of the first list is the cell of the second list at the position. Proof sketch: the
cell is the optional element at the position, which {name}`List.getElem?_append_right` moves. -/
theorem getD_append_length_add {α : Type} (first second : List α) (position : Nat) (default : α) :
    (first ++ second).getD (first.length + position) default = second.getD position default := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), Nat.add_sub_cancel_left,
    ← List.getD_eq_getElem?_getD]

/-- For every two lists, a position inside the first list and a default, the cell of the joined list at the position
is the cell of the first list. Proof sketch: {name}`List.getElem?_append_left`. -/
theorem getD_append_of_lt {α : Type} (first second : List α) {position : Nat} (inside : position < first.length)
    (default : α) : (first ++ second).getD position default = first.getD position default := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_left inside, ← List.getD_eq_getElem?_getD]

/-- For every list and test, the rows kept by the test, mapped to anything, are empty exactly when no element passes
the test. Proof sketch: a list is empty when no element is kept ({name}`List.filter_eq_nil_iff`). -/
theorem isEmpty_filter_map {α β : Type} (elements : List α) (keep : α → Bool) (change : α → β) :
    ((elements.filter keep).map change).isEmpty = !elements.any keep := by
  rw [List.isEmpty_map]
  cases hany : elements.any keep
  · exact List.isEmpty_iff.mpr (List.filter_eq_nil_iff.mpr (by simpa using List.any_eq_false.mp hany))
  · obtain ⟨element, member, kept⟩ := List.any_eq_true.mp hany
    rw [List.isEmpty_eq_false_iff.mpr (List.ne_nil_of_mem (List.mem_filter.mpr ⟨member, kept⟩))]
    rfl

/-- For every list, tests and function, some element of the mapped kept list passes the second test exactly when some
element passes both tests after the function. Proof sketch: induction on the list. -/
theorem any_filter_map {α β : Type} (elements : List α) (keep : α → Bool) (change : α → β) (test : β → Bool) :
    ((elements.filter keep).map change).any test = elements.any (fun element => keep element && test (change element)) := by
  induction elements with
  | nil => rfl
  | cons element rest ih =>
    cases hkeep : keep element <;> simp [hkeep, ih]

end Belay.Sqlite.Model.Resolved
