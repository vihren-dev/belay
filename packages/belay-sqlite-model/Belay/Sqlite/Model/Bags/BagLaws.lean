module

public import Belay.Sqlite.Model.Bags.Bag
import all Belay.Sqlite.Model.Bags.Bag

public section

set_option doc.verso true

/-! Standalone laws for bags and nondeterministic choices, including extensionality and the lawful monad instance. -/

namespace Belay.Sqlite.Model.Bags

namespace ND
variable {α β γ : Type}

/-- For all {lit}`a` and {lit}`b`: {lit}`pure a` permits {lit}`b` if and only if {lit}`b = a`.
Proof sketch: by the definition of {lit}`pure`. -/
@[simp] theorem pure_apply (a b : α) : (pure a : ND α) b ↔ b = a := by rfl

/-- For all {lit}`m`, {lit}`f` and {lit}`b`: {lit}`m >>= f` permits {lit}`b` if and only if there is a result {lit}`a` of
{lit}`m` such that {lit}`f a` permits {lit}`b`.
Proof sketch: by the definition of {lit}`>>=`. -/
@[simp] theorem bind_apply (m : ND α) (f : α → ND β) (b : β) :
    (m >>= f) b ↔ ∃ a, m a ∧ f a b := by rfl

/-- For all {lit}`f`, {lit}`m` and {lit}`b`: {lit}`f <$> m` permits {lit}`b` if and only if {lit}`b = f a` for a result {lit}`a`
of {lit}`m`.
Proof sketch: by definition, {lit}`f <$> m` is {lit}`m >>= fun a => pure (f a)`. -/
@[simp] theorem map_apply (f : α → β) (m : ND α) (b : β) :
    (f <$> m) b ↔ ∃ a, m a ∧ b = f a := by rfl

/-- For all result sets {lit}`m₁` and {lit}`m₂`: if they permit the same results, then they are
equal.
Proof sketch: function extensionality, and propositional extensionality for each result. -/
theorem ext {m₁ m₂ : ND α} (same : ∀ a, m₁ a ↔ m₂ a) : m₁ = m₂ :=
  funext fun a => propext (same a)

/-- The result sets obey the monad laws. Each law is a short argument about {lit}`∃` and {lit}`=`. -/
instance : LawfulMonad ND := LawfulMonad.mk' ND
  (id_map := fun _ => ext fun b => ⟨fun ⟨_, h, e⟩ => e ▸ h, fun h => ⟨b, h, rfl⟩⟩)
  (pure_bind := fun x _ => ext fun _ => ⟨fun ⟨_, e, h⟩ => e ▸ h, fun h => ⟨x, rfl, h⟩⟩)
  (bind_assoc := fun _ _ _ => ext fun _ =>
    ⟨fun ⟨_, ⟨a, ma, fab⟩, gbc⟩ => ⟨a, ma, _, fab, gbc⟩,
     fun ⟨a, ma, b, fab, gbc⟩ => ⟨b, ⟨a, ma, fab⟩, gbc⟩⟩)

end ND

namespace Bag
variable {α β : Type}

/-- For each bag {lit}`b` there is a list {lit}`l` whose bag is {lit}`b`.
Proof sketch: each class of the quotient has a list in it ({name}`Quotient.exists_rep`). -/
theorem exists_ofList (b : Bag α) : ∃ l, ofList l = b := Quotient.exists_rep b

/-- For each list {lit}`l`: the bag of {lit}`l` has as many rows as {lit}`l`.
Proof sketch: by definition: the number of rows of the bag of a list is its length. -/
@[simp] theorem card_ofList (l : List α) : card (ofList l) = l.length := by rfl

/-- For each {lit}`f` and list {lit}`l`: the map of the bag of {lit}`l` is the bag of the map of {lit}`l`.
Proof sketch: by definition: {lit}`map` on the bag of a list is the bag of the mapped list. -/
@[simp] theorem map_ofList (f : α → β) (l : List α) : map f (ofList l) = ofList (l.map f) :=
  by rfl

/-- For each {lit}`p` and list {lit}`l`: the filter of the bag of {lit}`l` is the bag of the filter of {lit}`l`.
Proof sketch: by definition: {lit}`filter` on the bag of a list is the bag of the filtered list. -/
@[simp] theorem filter_ofList (p : α → Bool) (l : List α) :
    filter p (ofList l) = ofList (l.filter p) := by rfl

/-- For all lists {lit}`l` and {lit}`m`: the union of their bags is the bag of {lit}`l ++ m`.
Proof sketch: by definition: the union of the bags of two lists is the bag of their concatenation. -/
@[simp] theorem ofList_append (l m : List α) : ofList l ++ ofList m = ofList (l ++ m) := by rfl

/-- For all lists {lit}`l` and {lit}`m`: the product of their bags is the bag of all pairs of a row of
{lit}`l` and a row of {lit}`m`.
Proof sketch: by definition: the product of the bags of two lists is the bag of the pairs of the
lists. -/
@[simp] theorem product_ofList (l : List α) (m : List β) :
    product (ofList l) (ofList m) = ofList (l.flatMap fun x => m.map (x, ·)) := by rfl

/-- For each row {lit}`a` and list {lit}`l`: {lit}`a` is in the bag of {lit}`l` if and only if {lit}`a` is in {lit}`l`. -/
@[simp] theorem mem_ofList {a : α} {l : List α} : a ∈ ofList l ↔ a ∈ l := by rfl

/-- Every bag map depends on the mapping function only on members of the bag. Use a
list representing the bag and apply list map congruence. -/
theorem map_congr_mem {α β : Type} {f g : α → β} (b : Bag α)
    (h : ∀ x ∈ b, f x = g x) : b.map f = b.map g := by
  obtain ⟨l, rfl⟩ := Bag.exists_ofList b
  exact congrArg Bag.ofList (List.map_congr_left h)

/-- A bag filter depends only on the tests of its members. Choose a list representing
the bag and compare the tests on that list. -/
theorem filter_congr_mem (b : Bag α) {f g : α → Bool}
    (h : ∀ x ∈ b, f x = g x) : b.filter f = b.filter g := by
  obtain ⟨l, rfl⟩ := Bag.exists_ofList b
  exact congrArg Bag.ofList (List.filter_congr h)

/-!
# The algebra of bags

The laws that a query rewriter uses to move WHERE, projections and UNION ALL. Each law holds
for every bag, so a rewrite with it never changes the rows of a result.
-/

variable {γ : Type}

/-- For all conditions {lit}`p` and {lit}`q` and each bag {lit}`b`: a filter by {lit}`p` and then a filter by {lit}`q`
is one filter by {lit}`p x && q x`.
Proof sketch: on the bag of a list, the law of lists {name}`List.filter_filter`. -/
theorem filter_filter (p q : α → Bool) (b : Bag α) :
    (b.filter p).filter q = b.filter (fun x => p x && q x) := by
  induction b using induction_on with
  | of_list l => simp only [filter_ofList, List.filter_filter, Bool.and_comm]

/-- For all functions {lit}`f` and {lit}`g` and each bag {lit}`b`: a map by {lit}`f` and then a map by {lit}`g` is one
map by {lit}`g ∘ f`.
Proof sketch: on the bag of a list, the law of lists {name}`List.map_map`. -/
theorem map_map (f : α → β) (g : β → γ) (b : Bag α) : (b.map f).map g = b.map (g ∘ f) := by
  induction b using induction_on with
  | of_list l => simp only [map_ofList, List.map_map]

/-- For each function {lit}`f`, condition {lit}`p` and bag {lit}`b`: a filter by {lit}`p` after a map by {lit}`f` is a
filter by {lit}`p ∘ f` before the map.
Proof sketch: on the bag of a list, the law of lists {name}`List.filter_map`. -/
theorem filter_map (f : α → β) (p : β → Bool) (b : Bag α) :
    (b.map f).filter p = (b.filter (p ∘ f)).map f := by
  induction b using induction_on with
  | of_list l => simp only [map_ofList, filter_ofList, List.filter_map]

/-- For each condition {lit}`p` and all bags {lit}`b` and {lit}`c`: a filter of a union is the union of the
filters.
Proof sketch: on the bags of two lists, the law of lists {name}`List.filter_append`. -/
theorem filter_append (p : α → Bool) (b c : Bag α) :
    (b ++ c).filter p = b.filter p ++ c.filter p := by
  induction b using induction_on with
  | of_list l => induction c using induction_on with
    | of_list m => simp only [ofList_append, filter_ofList, List.filter_append]

/-- For each function {lit}`f` and all bags {lit}`b` and {lit}`c`: a map of a union is the union of the
maps.
Proof sketch: on the bags of two lists, the law of lists {name}`List.map_append`. -/
theorem map_append (f : α → β) (b c : Bag α) : (b ++ c).map f = b.map f ++ c.map f := by
  induction b using induction_on with
  | of_list l => induction c using induction_on with
    | of_list m => simp only [ofList_append, map_ofList, List.map_append]

/-- For each bag {lit}`b`: the empty bag is a unit of UNION ALL on the left.
Proof sketch: on the bag of a list, by definition. -/
@[simp] theorem nil_append (b : Bag α) : ofList [] ++ b = b := by
  induction b using induction_on with
  | of_list l => rfl

/-- For each bag {lit}`b`: the empty bag is a unit of UNION ALL on the right.
Proof sketch: {name}`append_comm`, then {name}`nil_append`. -/
@[simp] theorem append_nil (b : Bag α) : b ++ ofList [] = b := by
  rw [append_comm, nil_append]

/-- For all bags {lit}`b` and {lit}`c`: the union has {lit}`card b + card c` rows.
Proof sketch: on the bags of two lists, the length of a concatenation is the sum of the lengths. -/
@[simp] theorem card_append (b c : Bag α) : (b ++ c).card = b.card + c.card := by
  induction b using induction_on with
  | of_list l => induction c using induction_on with
    | of_list m => simp only [ofList_append, card_ofList, List.length_append]

/-- For each function {lit}`f` and bag {lit}`b`: a map keeps the number of rows.
Proof sketch: on the bag of a list, a map keeps the length. -/
@[simp] theorem card_map (f : α → β) (b : Bag α) : (b.map f).card = b.card := by
  induction b using induction_on with
  | of_list l => simp only [map_ofList, card_ofList, List.length_map]

/-- For each condition {lit}`p` and bag {lit}`b`: a filter does not add rows.
Proof sketch: on the bag of a list, a filter does not make a list longer. -/
theorem card_filter_le (p : α → Bool) (b : Bag α) : (b.filter p).card ≤ b.card := by
  induction b using induction_on with
  | of_list l => exact List.length_filter_le p l

/-- For all lists {lit}`l` and {lit}`m` and tests {lit}`p` and {lit}`q`: the pairs of {lit}`l` with {lit}`m` whose first part
passes {lit}`p` and whose second part passes {lit}`q` are the pairs of {lit}`l.filter p` with {lit}`m.filter q`,
in the same order.
Proof sketch: induction on {lit}`l`. A row {lit}`x` with {lit}`p x` false gives no pair; a row with
{lit}`p x` true gives its pairs with the rows of {lit}`m` that satisfy {lit}`q`. -/
private theorem filter_pairs (p : α → Bool) (q : β → Bool) (l : List α) (m : List β) :
    (l.flatMap fun x => m.map (x, ·)).filter (fun pr => p pr.1 && q pr.2) =
      (l.filter p).flatMap fun x => (m.filter q).map (x, ·) := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    cases hx : p x <;>
      simp [List.flatMap_cons, List.filter_append, List.filter_map, hx, ih, Function.comp_def]

/-- For all conditions {lit}`p` on the left rows and {lit}`q` on the right rows, and all bags {lit}`b` and
{lit}`c`: a filter of the product by {lit}`p` on the left component and {lit}`q` on the right component is
the product of the filtered bags. A join condition that splits into a condition on each side
can move below the join.
Proof sketch: on the bags of two lists, {name}`filter_pairs`. -/
theorem filter_product (p : α → Bool) (q : β → Bool) (b : Bag α) (c : Bag β) :
    (b.product c).filter (fun pr => p pr.1 && q pr.2) = (b.filter p).product (c.filter q) := by
  induction b using induction_on with
  | of_list l => induction c using induction_on with
    | of_list m => simp only [product_ofList, filter_ofList, filter_pairs]

/-- For each condition {lit}`p` on the left rows and all bags {lit}`b` and {lit}`c`: a filter of the product
by {lit}`p` on the left component is the product of the filtered left bag with {lit}`c`.
Proof sketch: {name}`filter_product` with the condition that is always true on the right. -/
theorem filter_product_left (p : α → Bool) (b : Bag α) (c : Bag β) :
    (b.product c).filter (fun pr => p pr.1) = (b.filter p).product c := by
  have h := filter_product p (fun _ => true) b c
  induction c using induction_on with
  | of_list m => simpa [List.filter_eq_self.mpr fun _ _ => rfl] using h

/-- For each condition {lit}`q` on the right rows and all bags {lit}`b` and {lit}`c`: a filter of the product
by {lit}`q` on the right component is the product of {lit}`b` with the filtered right bag.
Proof sketch: {name}`filter_product` with the condition that is always true on the left. -/
theorem filter_product_right (q : β → Bool) (b : Bag α) (c : Bag β) :
    (b.product c).filter (fun pr => q pr.2) = b.product (c.filter q) := by
  have h := filter_product (fun _ => true) q b c
  induction b using induction_on with
  | of_list l => simpa [List.filter_eq_self.mpr fun _ _ => rfl] using h

/-- For all bags {lit}`b` and {lit}`c`: the product has {lit}`card b * card c` rows.
Proof sketch: on the bags of two lists, induction on the left list: each of its rows gives as many
pairs as the right list has rows. -/
theorem card_product (b : Bag α) (c : Bag β) : (b.product c).card = b.card * c.card := by
  induction b using induction_on with
  | of_list l => induction c using induction_on with
    | of_list m =>
      simp only [product_ofList, card_ofList]
      induction l with
      | nil => simp
      | cons x l ih => simp [List.flatMap_cons, ih, Nat.succ_mul, Nat.add_comm]

/-! Laws for filtering and mapping bags in a single pass. -/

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

/-! A pairwise exclusion property bounds the number of matches in a list.
The unique key lookup proof uses this bound to rule out two matching rows. -/

namespace Belay.Sqlite.Model

/-- For every list and property: if no two elements of the list, in list order, both have the
property, at most one element of the list has it. Proof sketch: induction on the list; when the
head has the property, no later element has it. -/
theorem filter_length_le_one_of_pairwise {α} {property : α → Bool} :
    ∀ {list : List α}, list.Pairwise (fun a b => ¬(property a = true ∧ property b = true)) →
      (list.filter property).length ≤ 1
  | [], _ => by simp
  | head :: rest, pairwise => by
    rw [List.pairwise_cons] at pairwise
    by_cases holds : property head = true
    · have none : rest.filter property = [] :=
        List.filter_eq_nil_iff.mpr fun other member atOther => pairwise.1 other member ⟨holds, by simpa using atOther⟩
      simp [holds, none]
    · simpa [List.filter_cons, holds] using filter_length_le_one_of_pairwise pairwise.2

end Belay.Sqlite.Model

/-! Relations between Boolean row filters on one input. For a SQL condition, the filter
returns true exactly when the WHERE clause accepts the row. Its Boolean complement therefore
includes rows for which the SQL condition evaluates to NULL. -/

namespace Belay.Sqlite.Model.RowFilter

variable {α : Type u}

/-- Every input row accepted by the first filter is also accepted by the second. -/
def ImpliesOn (rows : List α) (p q : α → Bool) : Prop :=
  ∀ row ∈ rows, p row = true → q row = true

/-- The two filters accept exactly the same rows of this input. -/
def AgreeOn (rows : List α) (p q : α → Bool) : Prop :=
  ∀ row ∈ rows, p row = q row

/-- The filter rejects every row in the input. -/
def EmptyOn (rows : List α) (p : α → Bool) : Prop :=
  ∀ row ∈ rows, p row = false

/-- No row in the input passes both filters. -/
def DisjointOn (rows : List α) (p q : α → Bool) : Prop :=
  ∀ row ∈ rows, p row = true → q row = false

/-- For any input and filters, implication holds exactly when no row passes the first filter
and fails the second. Proof sketch: expand the Boolean test for a counterexample. -/
theorem impliesOn_iff_no_counterexample (rows : List α) (p q : α → Bool) :
    ImpliesOn rows p q ↔ EmptyOn rows (fun row => p row && !q row) := by
  simp [ImpliesOn, EmptyOn]

/-- For any input and filters, implication holds exactly when every member of the first
filtered list occurs in the second. Proof sketch: use membership in a filtered list in both directions. -/
theorem impliesOn_iff_subset (rows : List α) (p q : α → Bool) :
    ImpliesOn rows p q ↔ rows.filter p ⊆ rows.filter q := by
  constructor
  · intro h row member
    obtain ⟨seen, kept⟩ := List.mem_filter.mp member
    exact List.mem_filter.mpr ⟨seen, h row seen kept⟩
  · intro h row seen kept
    exact (List.mem_filter.mp (h (List.mem_filter.mpr ⟨seen, kept⟩))).2

/-- For any input and filters, agreement holds exactly when the two filtered lists are equal,
including order and repetitions. Proof sketch: agreement preserves filtering. In the reverse
direction, a row kept on either side occurs on the other side. -/
theorem agreeOn_iff_filter_eq (rows : List α) (p q : α → Bool) :
    AgreeOn rows p q ↔ rows.filter p = rows.filter q := by
  refine ⟨List.filter_congr, fun eq row seen => Bool.eq_iff_iff.mpr ?_⟩
  exact ⟨(impliesOn_iff_subset ..).mpr (eq ▸ List.Subset.refl _) row seen,
    (impliesOn_iff_subset ..).mpr (eq.symm ▸ List.Subset.refl _) row seen⟩

/-- For any input and filter, the filter rejects every input row exactly when filtering gives
the empty list. Proof sketch: use the empty-list rule for filtering. -/
theorem emptyOn_iff_filter_eq_nil (rows : List α) (p : α → Bool) :
    EmptyOn rows p ↔ rows.filter p = [] := by
  simp [EmptyOn, List.filter_eq_nil_iff]

/-- For any input and filters, the filters are disjoint exactly when every row accepted by the
first passes the complement of the second. Proof sketch: accepting the Boolean complement means rejecting the
original filter. -/
theorem disjointOn_iff_impliesOn_complement (rows : List α) (p q : α → Bool) :
    DisjointOn rows p q ↔ ImpliesOn rows p (fun row => !q row) := by
  simp [DisjointOn, ImpliesOn]

/-- For any two inputs, if the second contains exactly the rows of the first that pass a
restriction, selecting and projecting from the second gives the same bag as selecting with
both filters and projecting from the first. For example, the restriction can describe rows
that survive a DELETE. Proof sketch: filtering and mapping preserve permutations, and
successive filters select the conjunction of their predicates. -/
theorem project_after_restrict {xs ys : List α} {survives : α → Bool}
    (effect : ys.Perm (xs.filter survives)) (keep : α → Bool) (project : α → β) :
    ((ys.filter keep).map project).Perm
      ((xs.filter (fun row => survives row && keep row)).map project) := by
  simpa only [List.filter_filter, Bool.and_comm] using (effect.filter keep).map project

/-- A projection preserves the length of both lists, so a sublist with the same projected
bag as the original list contains every entry. -/
private theorem projected_sublist_perm_iff {xs ys : List α} (sub : ys.Sublist xs) (project : α → β) :
    (ys.map project).Perm (xs.map project) ↔ ys = xs := by
  refine ⟨fun same => sub.eq_of_length (by simpa using same.length_eq), ?_⟩
  rintro rfl
  exact List.Perm.refl _

/-- For every input, two filters and a projection, adding the extra filter preserves the
projected bag exactly when every selected input row passes that filter ({name}`ImpliesOn`).
Even a constant projection records one entry per selected row. Proof sketch: filtering
takes a sublist. Its projection has the original bag exactly when the sublist is the full
selected list, which means every selected row passes the extra filter. -/
theorem project_restrict_iff (xs : List α) (keep extra : α → Bool) (project : α → β) :
    ((xs.filter (fun row => extra row && keep row)).map project).Perm ((xs.filter keep).map project) ↔
      ImpliesOn xs keep extra := by
  rw [← List.filter_filter, projected_sublist_perm_iff List.filter_sublist, List.filter_eq_self]
  simp [ImpliesOn, List.mem_filter]

end Belay.Sqlite.Model.RowFilter
