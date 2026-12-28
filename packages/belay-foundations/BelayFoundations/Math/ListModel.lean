import BelayFoundations.Math.Collection
import BelayFoundations.Math.Order

set_option doc.verso true

/-! Implement finite collections with lists. The refinement laws connect list
operations to membership, multiplicity, lookup and order specifications. -/

namespace BelayFoundations.ListModel
variable {A B I K V : Type}

/-- Read every element in list order. Use this view when position matters. -/
def sequence (xs : List A) : Sequence A := ⟨xs.length, xs.get⟩

/-- Every sequence lookup corresponds to the same position in the input list. -/
theorem sequence_ok (xs : List A) (i : Fin xs.length) :
    (sequence xs).atIndex i = xs[i.val] := rfl

/-- Forget order and multiplicity. -/
def support (xs : List A) : SetOf A := fun a => a ∈ xs

/-- Retain multiplicity while forgetting order. -/
def bag [DecidableEq A] (xs : List A) : Bag A := fun a => xs.count a

/-- Boolean membership agrees with extensional membership for every key and list. -/
theorem contains_ok [DecidableEq A] (xs : List A) (a : A) :
    xs.contains a ↔ support xs a := by simp [support]

/-- At every key and list, positive multiplicity is exactly membership. -/
theorem bag_support [DecidableEq A] (xs : List A) (a : A) :
    0 < bag xs a ↔ support xs a := List.count_pos_iff

/-- For any projection and output key, membership means some source element maps there. -/
theorem project_support (xs : List A) (f : A → B) (b : B) :
    support (xs.map f) b ↔ ∃ a ∈ xs, f a = b := List.mem_map

/-- For any projection and output key, multiplicity counts every source occurrence mapping there. -/
theorem project_bag [DecidableEq B] (xs : List A) (f : A → B) (b : B) :
    bag (xs.map f) b = (xs.filter fun a => f a == b).length := by
  simp [bag, List.count_eq_length_filter, List.filter_map, Function.comp_def]

/-- For any two lists, appending adds their weights at every key. -/
theorem append_bag [DecidableEq A] (xs ys : List A) (a : A) :
    bag (xs ++ ys) a = bag xs a + bag ys a := List.count_append

/-- Conflicts require a caller-supplied policy. The left input comes earlier in the list.
Use {lean}`fun a (_ : Nat) => a` to keep the first value for natural numbers. -/
def toMap [DecidableEq K] (resolve : V → V → V) (xs : List (K × V)) : PartialMap K V :=
  fun k => xs.foldr (fun (j,v) tail =>
    if j = k then some (tail.elim v (resolve v)) else tail) none

/-- Every lookup in the empty map is absent, independently of conflict policy. -/
theorem empty_map [DecidableEq K] (resolve : V → V → V) (k : K) :
    toMap resolve [] k = none := rfl

/-- Inserting at the front affects only the matching key. There it returns the new
value if absent, or combines it with the resolved tail using the supplied policy. -/
theorem insert_map [DecidableEq K] (resolve : V → V → V) (xs : List (K × V)) (j k : K) (v : V) :
    toMap resolve ((j,v) :: xs) k =
      if j = k then some ((toMap resolve xs k).elim v (resolve v)) else toMap resolve xs k := rfl

/-- Check precedence and pins on occurrence identities while preserving full rows.
Require distinct input identities and a permutation of the input rows. -/
def ValidOrder (source rows : List (Occurrence I A)) (p : Order.Strict I)
    (pins : List (Order.Pin I)) :=
  rows.Perm source ∧ Order.Legal (source.map Occurrence.key) p pins (rows.map Occurrence.key)

/-- Every valid order preserves all multiplicities, even when distinct identities
carry equal values. Map the row permutation to values and apply count invariance. -/
theorem order_bag [DecidableEq A] {source rows : List (Occurrence I A)} {p : Order.Strict I}
    {pins : List (Order.Pin I)} (h : ValidOrder source rows p pins) :
    bag (rows.map Occurrence.value) = bag (source.map Occurrence.value) :=
  funext fun _ => (Order.values h.1).count_eq _

/-! A projection may collapse several rows.
For example {lean}`bag ([1,2].map (fun _ => 0)) 0` counts both. -/
end BelayFoundations.ListModel
