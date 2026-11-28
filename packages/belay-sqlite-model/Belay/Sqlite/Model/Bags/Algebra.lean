import Belay.Sqlite.Model.Bags.Bag

set_option doc.verso true

/-!
# The algebra of bags

The laws that a query rewriter uses to move WHERE, projections and UNION ALL. Each law holds
for every bag, so a rewrite with it never changes the rows of a result.
-/

namespace Belay.Sqlite.Model.Bags

namespace Bag
variable {α β γ : Type}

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

/-- For all bags {lit}`b` and {lit}`c`: UNION ALL is commutative, {lit}`b ++ c = c ++ b`.
Proof sketch: on the bags of two lists: {lit}`l ++ m` is a permutation of {lit}`m ++ l`. -/
theorem append_comm (b c : Bag α) : b ++ c = c ++ b := by
  induction b using induction_on with
  | of_list l => induction c using induction_on with
    | of_list m => exact ofList_eq_iff.mpr List.perm_append_comm

/-- For all bags {lit}`b`, {lit}`c` and {lit}`d`: UNION ALL is associative.
Proof sketch: on the bags of three lists, the law of lists {name}`List.append_assoc`. -/
theorem append_assoc (b c d : Bag α) : b ++ c ++ d = b ++ (c ++ d) := by
  induction b using induction_on with
  | of_list l => induction c using induction_on with
    | of_list m => induction d using induction_on with
      | of_list n => simp only [ofList_append, List.append_assoc]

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

end Bag

end Belay.Sqlite.Model.Bags
