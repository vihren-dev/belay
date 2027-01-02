set_option doc.verso true

/-! Specify membership, multiplicity, lookup and position independently of storage.
Boolean and natural weights give common operations for sets and bags. -/

namespace BelayFoundations

/-- Extensional membership. A predicate need not be decidable or finite. -/
abbrev SetOf (A : Type) := A → Prop

/-- Extensional multiplicity. Zero means absence. -/
abbrev Bag (A : Type) := A → Nat

/-- Each key has at most one value. Use {name}`Option.none` for absence. -/
abbrev PartialMap (K V : Type) := K → Option V

/-- A finite sequence is completely determined by its indexed lookups. -/
structure Sequence (A : Type) where
  /-- Number of positions. -/
  length : Nat
  /-- Value at each in-bounds position, starting at zero. -/
  atIndex : Fin length → A

namespace Weighted


/-- Only the algebra used by these queries, without a hierarchy of instances. -/
structure Algebra (W : Type) where
  /-- Weight of an absent row. -/
  zero : W
  /-- Combine alternatives, such as duplicate matches. -/
  plus : W → W → W
  /-- Combine contributions from matching rows. -/
  times : W → W → W
  /-- Grouping three alternatives either way yields the same weight. -/
  assoc : ∀ a b c, plus (plus a b) c = plus a (plus b c)
  /-- Any two alternatives can be exchanged. -/
  comm : ∀ a b, plus a b = plus b a
  /-- Adding absence on the left preserves every weight. -/
  zero_add : ∀ a, plus zero a = a
  /-- Grouping three matching contributions either way gives the same product. -/
  mul_assoc : ∀ a b c, times (times a b) c = times a (times b c)
  /-- An absent left row gives zero for every right row. -/
  zero_mul : ∀ a, times zero a = zero
  /-- An absent right row gives zero for every left row. -/
  mul_zero : ∀ a, times a zero = zero
  /-- Multiplying any sum on the left distributes over the two alternatives. -/
  mul_add : ∀ a b c, times a (plus b c) = plus (times a b) (times a c)
  /-- Multiplying any sum on the right distributes over the two alternatives. -/
  add_mul : ∀ a b c, times (plus a b) c = plus (times a c) (times b c)

/-- Existence forgets duplicate witnesses. -/
def sets : Algebra Bool where
  zero := false
  plus := (· || ·)
  times := (· && ·)
  assoc := Bool.or_assoc
  comm := Bool.or_comm
  zero_add := Bool.false_or
  mul_assoc := Bool.and_assoc
  zero_mul := Bool.false_and
  mul_zero := Bool.and_false
  mul_add := Bool.and_or_distrib_left
  add_mul := Bool.and_or_distrib_right

/-- Multiplicity retains every matching pair. -/
def bags : Algebra Nat where
  zero := 0
  plus := (· + ·)
  times := (· * ·)
  assoc := Nat.add_assoc
  comm := Nat.add_comm
  zero_add := Nat.zero_add
  mul_assoc := Nat.mul_assoc
  zero_mul := Nat.zero_mul
  mul_zero := Nat.mul_zero
  mul_add := Nat.mul_add
  add_mul := Nat.add_mul

namespace Algebra
variable {A B C W : Type} (k : Algebra W)

/-- Add contributions from every enumerated key. -/
def aggregate (xs : List B) (f : B → W) := xs.foldr (fun b n => k.plus (f b) n) k.zero

/-- Combine two relations pointwise. -/
def union (r s : A → B → W) := fun a b => k.plus (r a b) (s a b)

/-- Discard failing rows. -/
def select (p : A → B → Bool) (r : A → B → W) :=
  fun a b => if p a b then r a b else k.zero

/-- Forget the second coordinate. -/
def project (xs : List B) (r : A → B → W) := fun a => k.aggregate xs (r a)

/-- Retain the intermediate key in the result. -/
def join (r : A → B → W) (s : B → C → W) :=
  fun a b c => k.times (r a b) (s b c)

/-- Project the matching intermediate key away. -/
def compose (xs : List B) (r : A → B → W) (s : B → C → W) :=
  fun a c => k.aggregate xs (fun b => k.join r s a b c)

/-- For any three relations, joining a union on the left adds the two join weights at each row. -/
theorem join_left (r t : A → B → W) (s : B → C → W) :
    k.join (k.union r t) s = fun a b c => k.plus (k.join r s a b c) (k.join t s a b c) := by
  funext a b c; exact k.add_mul _ _ _

/-- For any three relations, joining a union on the right adds the two join weights at each row. -/
theorem join_right (r : A → B → W) (s t : B → C → W) :
    k.join r (k.union s t) = fun a b c => k.plus (k.join r s a b c) (k.join r t a b c) := by
  funext a b c; exact k.mul_add _ _ _

/-- In any sum of three terms, the first two may trade places by associativity and commutativity. -/
theorem shuffle (a b c : W) : k.plus a (k.plus b c) = k.plus b (k.plus a c) := by
  rw [← k.assoc, k.comm a b, k.assoc]

/-- Every permutation preserves every aggregate. Induct on the permutation, using
commutativity for adjacent swaps. -/
theorem perm {xs ys : List B} (h : xs.Perm ys) (f : B → W) :
    k.aggregate xs f = k.aggregate ys f := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp only [aggregate, List.foldr_cons] at *; rw [ih]
  | swap => exact k.shuffle _ _ _
  | trans _ _ h g => exact h.trans g

/-- For every list and pair of contributions the total of their sums equals the sum of
their totals. Induct on the list and swap the middle terms. -/
theorem aggregate_add (xs : List B) (f g : B → W) :
    k.aggregate xs (fun b => k.plus (f b) (g b)) = k.plus (k.aggregate xs f) (k.aggregate xs g) := by
  induction xs with
  | nil => exact (k.zero_add _).symm
  | cons b bs ih =>
    simp only [aggregate, List.foldr_cons] at *
    rw [ih, k.assoc, k.assoc, k.shuffle (g b)]

/-- On any list of keys, projecting a union adds the two projected weights at every output. -/
theorem project_union (xs : List B) (r s : A → B → W) :
    k.project xs (k.union r s) = fun a => k.plus (k.project xs r a) (k.project xs s a) := by
  funext a; exact k.aggregate_add xs (r a) (s a)

end Algebra
variable {I W X : Type}


/-- An executable enumeration of candidate identities, with uniqueness checked. -/
structure Domain (I : Type) where
  /-- Candidate keys in any convenient order. -/
  ids : List I
  /-- No key occurs twice. -/
  unique : ids.Nodup

/-- Every key whose weight differs from {name}`Algebra.zero` occurs
in {name}`Domain.ids`. A key with zero weight may be present or absent. -/
def Covers (k : Algebra W) (f : I → W) (d : Domain I) :=
  ∀ i, f i ≠ k.zero → i ∈ d.ids

/-- At every index the same enumeration contains every key with nonzero weight
at that index. Keys with zero weight may also appear. -/
def Uniform (k : Algebra W) (f : X → I → W) (d : Domain I) :=
  ∀ x, Covers k (f x) d

/-- Certified aggregation does not compute or test the coverage proof. -/
def total (k : Algebra W) (f : I → W) (d : Domain I) (_ : Covers k f d) :=
  k.aggregate d.ids f

/-- Zero-weight entries can be skipped. Filtering any list preserves its total whenever every rejected key contributes zero.
Induct on the list and use the left identity for rejected keys. -/
theorem prune (k : Algebra W) (f : I → W) (p : I → Bool)
    (safe : ∀ i, p i = false → f i = k.zero) (xs : List I) :
    k.aggregate (xs.filter p) f = k.aggregate xs f := by
  induction xs with
  | nil => rfl
  | cons i xs ih =>
    cases h : p i
    · simp [h, Algebra.aggregate, safe i h, k.zero_add] at ih ⊢
      exact ih
    · simp only [Algebra.aggregate, List.filter_cons, h, ↓reduceIte, List.foldr_cons] at ih ⊢
      rw [ih]

/-- Every sufficient enumeration yields the same answer, even with different extra keys.
Remove zero contributions and use uniqueness and mutual coverage to obtain a permutation. -/
theorem independent (k : Algebra W) (f : I → W) {d e : Domain I}
    (hd : Covers k f d) (he : Covers k f e) : total k f d hd = total k f e he := by
  classical
  let p := fun i => decide (f i ≠ k.zero)
  have safe : ∀ i, p i = false → f i = k.zero := by simp [p]
  unfold total
  rw [← prune k f p safe d.ids, ← prune k f p safe e.ids]
  apply k.perm
  apply (List.perm_ext_iff_of_nodup (d.unique.sublist List.filter_sublist)
    (e.unique.sublist List.filter_sublist)).mpr
  intro i
  simp only [List.mem_filter, p, decide_eq_true_eq]
  exact ⟨fun h => ⟨he i h.2, h.2⟩, fun h => ⟨hd i h.2, h.2⟩⟩

/-- A dynamic cover agrees with a uniform one at the supplied index. -/
theorem specialize (k : Algebra W) (f : X → I → W) {d e : Domain I}
    (hd : Uniform k f d) (x : X) (he : Covers k (f x) e) :
    total k (f x) d (hd x) = total k (f x) e he := independent k _ _ _


/-- Forget an entire coordinate. Every nonzero weight in every fiber must be covered. -/
def projectAll {A : Type} (k : Algebra W) (r : A → I → W) (d : Domain I)
    (covers : Uniform k r d) : A → W := fun a => total k (r a) d (covers a)

/-! Use {name}`sets` for membership and {name}`bags` for counts.
For example {assert}`bags.union (fun (_ _ : Nat) => 1) (fun _ _ => 1) 3 4 = 2`.
Use {name}`Algebra.project` over the supplied list, which counts repeated keys
repeatedly. Use {name}`projectAll` to project over the entire support. -/
end Weighted
end BelayFoundations
