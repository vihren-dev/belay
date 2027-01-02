import BelayFoundations.Math.Collection

set_option doc.verso true

/-! Combine contributions in sequence order. The laws show when flattening nested
collections, replacing a block or reordering elements preserves the result. -/

namespace BelayFoundations


/-- A monoid for ordered aggregation. Use list append to retain the order,
or {name}`Weighted.bags` with the adapter below for summation. -/
structure Combine (W : Type) where
  /-- Result on empty input. -/
  unit : W
  /-- Combine adjacent results in input order. -/
  add : W → W → W
  /-- Every three results combine equally under either grouping. -/
  assoc : ∀ a b c, add (add a b) c = add a (add b c)
  /-- Combining any result with an empty right operand returns that result. -/
  right : ∀ a, add a unit = a
  /-- Combining an empty left operand with any result returns that result. -/
  left : ∀ a, add unit a = a

namespace Combine
variable {W A B : Type} (m : Combine W)

/-- Reuse set and bag semantics without requiring multiplication from other clients. -/
def ofWeighted (k : Weighted.Algebra W) : Combine W :=
  ⟨k.zero, k.plus, k.assoc, fun a => by rw [k.comm, k.zero_add], k.zero_add⟩

/-- Interpret each occurrence exactly once. -/
def total (xs : List A) (f : A → W) := xs.foldr (fun a z => m.add (f a) z) m.unit

/-- For every weighted algebra, list and contribution, the adapted total equals the weighted sum. -/
theorem agrees (k : Weighted.Algebra W) (xs : List A) (f : A → W) :
    (ofWeighted k).total xs f = k.aggregate xs f := rfl

/-- For a commutative combination the first two of any three terms may trade places.
Reassociate to bring the two terms together. -/
theorem swap (comm : ∀ a b, m.add a b = m.add b a) (a b c : W) : m.add a (m.add b c) = m.add b (m.add a c) := by
  rw [← m.assoc, comm a b, m.assoc]

/-- If combination commutes, every permutation preserves every total. Induct on the
permutation and use commutativity on each adjacent swap. -/
theorem perm (comm : ∀ a b, m.add a b = m.add b a) {xs ys : List A} (h : xs.Perm ys) (f : A → W) :
    m.total xs f = m.total ys f := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp only [total, List.foldr_cons] at *; rw [ih]
  | swap => exact m.swap comm _ _ _
  | trans _ _ h g => exact h.trans g

/-- For every pair of lists the total of their concatenation combines the two totals.
Induct on the first list, using associativity at each head. -/
theorem append (xs ys : List A) (f : A → W) :
    m.total (xs ++ ys) f = m.add (m.total xs f) (m.total ys f) := by
  induction xs with
  | nil => exact (m.left _).symm
  | cons a xs ih => simp only [total, List.cons_append, List.foldr_cons] at *; rw [ih, m.assoc]

/-- For every list, mapping before aggregation equals composing the contribution with the map. -/
theorem project (xs : List A) (g : A → B) (f : B → W) :
    m.total (xs.map g) f = m.total xs (f ∘ g) := by
  simp [total, List.foldr_map]

/-- For every filter and list, aggregating survivors equals giving rejected items the identity.
Induct on the list and split on the head predicate. -/
theorem select (xs : List A) (p : A → Bool) (f : A → W) :
    m.total (xs.filter p) f = m.total xs (fun a => if p a then f a else m.unit) := by
  induction xs with
  | nil => rfl
  | cons a xs ih => cases h : p a <;> simp [total, h, m.left] at ih ⊢ <;> rw [ih]

/-- For every list and child function, aggregating children locally and combining gives
the same total as flattening. Split the flattened list into the first child list and the rest. -/
theorem nested (xs : List A) (children : A → List B) (f : B → W) :
    m.total (xs.flatMap children) f = m.total xs (fun a => m.total (children a) f) := by
  induction xs with
  | nil => rfl
  | cons a xs ih => rw [List.flatMap_cons, append, ih]; rfl

/-- The neutral element represents an absent occurrence. -/
def part (f : A → W) (a : Option A) := (a.map f).getD m.unit

/-- For every list, combining the optional head contribution with the tail total recovers
the original total. An absent head contributes the identity. -/
theorem split (xs : List A) (f : A → W) :
    m.add (m.part f xs.head?) (m.total xs.tail f) = m.total xs f := by
  cases xs with
  | nil => exact m.left _
  | cons => rfl

/-- For any prefix, block, suffix and contribution function, the
{name}`total` of their concatenation equals the result of combining the
prefix and block totals with {name}`Combine.add`, then adding the suffix
total on the right. Apply {name}`Combine.append` at both boundaries. -/
theorem local_update (before after block : List A) (f : A → W) :
    m.total (before ++ block ++ after) f =
      m.add (m.add (m.total before f) (m.total block f)) (m.total after f) := by
  rw [append, append]

/-- Every local replacement preserving the block total preserves the entire total,
including for order-sensitive combinations. Apply the update equation to both lists. -/
theorem conserve (before after old new : List A) (f : A → W)
    (same : m.total old f = m.total new f) :
    m.total (before ++ old ++ after) f = m.total (before ++ new ++ after) f := by
  rw [local_update, local_update, same]

/-! For example {lean}`(ofWeighted Weighted.bags).total [1,2,3] id` sums three numbers. -/
end Combine
end BelayFoundations
