import Belay.Sqlite.Model.Bags.Algebra

set_option doc.verso true

/-!
# A map that can drop rows

{lit}`Bag.filterMap f` maps each row with {lit}`f` and drops each row for which {lit}`f` gives
{lit}`none`. For example, HAVING gives an optional record for each group, and the result keeps the
records that are present. A map ({name}`Belay.Sqlite.Model.Bags.Bag.map`) and a filter
({name}`Belay.Sqlite.Model.Bags.Bag.filter`) are special cases ({lit}`filterMap_some`,
{lit}`filterMap_guard`).
-/

namespace Belay.Sqlite.Model.Bags

namespace Bag
variable {α β γ : Type}

/-- The rows that {lit}`f` maps to a value, each replaced by its value. A row for which {lit}`f`
gives {lit}`none` is dropped. For example, {lit}`fun n => if n = 0 then none else some (n + 1)`
maps the bag of {lit}`[0, 1, 2]` to the bag of {lit}`[2, 3]`. For a plain map, use
{name}`map`. -/
def filterMap (f : α → Option β) : Bag α → Bag β :=
  Quotient.lift (fun l => ofList (l.filterMap f)) fun _ _ p => Quotient.sound (p.filterMap f)

/-- For each function {lit}`f` and list {lit}`l`: {name}`filterMap` of the bag of {lit}`l` is
the bag of {name}`List.filterMap` of {lit}`l`.
Proof sketch: by definition. -/
@[simp] theorem filterMap_ofList (f : α → Option β) (l : List α) :
    filterMap f (ofList l) = ofList (l.filterMap f) := rfl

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
