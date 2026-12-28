import BelayFoundations.Collection
import BelayFoundations.Math.Fold
import BelayFoundations.Math.Summary

set_option doc.verso true

namespace BelayFoundations.Deferred.Collection
variable {X A B : Type}

/-- Count a predicate on the unordered view at the current world. -/
def amount (c : Collection X A) (q : A → Bool) (x : X) :=
  (c.items.eval x).countP q

/-- Only the contribution of the removed occurrence depends on its position. -/
def loss (c : Collection X A) (q : A → Bool) (x : X) :=
  ((c.first.eval x).any q).toNat

namespace Laws
variable (c : Collection X A) (p : Deferred X (A → Bool)) (f : Deferred X (A → B))
  (q : A → Bool) (x : X)

/-- For every index and predicate, counting matches on either view gives the same answer
by permutation invariance. -/
theorem ordered_amount : c.amount q x = (c.ordered.eval x).countP q :=
  ((c.same x).countP_eq q).symm

/-- At every index a shuffled list has its original length. -/
@[scoped simp] theorem shuffle_count (xs : List A) (g : X → List A) (h : ∀ i, (g i).Perm xs) :
    ((shuffled xs g h).count).eval x = xs.length := rfl

/-- For every shuffle, index and predicate, counting matches on the original list suffices. -/
@[scoped simp] theorem shuffle_amount (xs : List A) (g : X → List A) (h : ∀ i, (g i).Perm xs) :
    (shuffled xs g h).amount q x = xs.countP q := rfl

/-- Every projection preserves the count at each index, even when values coincide. -/
@[scoped simp] theorem project_count :
    ((c.project f).count).eval x = c.count.eval x := by rfl

/-- At every index a filtered count counts matches of the filter there.
Use the bag length and the correspondence between filtering and counting. -/
@[scoped simp] theorem keep_count :
    ((c.keep p).count).eval x = c.amount (p.eval x) x := by
  simp [keep, ofViews, count, amount, List.countP_eq_length_filter]

/-- At every index removing the first occurrence decrements the count down to zero. -/
@[scoped simp] theorem tail_count :
    c.tail.count.eval x = c.count.eval x - 1 := by
  rw [count_tail, eval_map]

/-- After filtering, every predicate counts exactly the source occurrences passing both tests. -/
@[scoped simp] theorem keep_amount :
    (c.keep p).amount q x = c.amount (fun a => q a && p.eval x a) x := by
  simp [amount, keep, ofViews, List.countP_filter]

/-- After projection, every predicate counts matches of its composition with the projection. -/
@[scoped simp] theorem project_amount (r : B → Bool) :
    (c.project f).amount r x = c.amount (r ∘ f.eval x) x := by
  simp [amount, project, List.countP_map]

/-- For every projection and predicate, the first projected contribution equals the
original first contribution with the composed predicate, including on empty input. -/
@[scoped simp] theorem project_loss (r : B → Bool) :
    (c.project f).loss r x = c.loss (r ∘ f.eval x) x := by
  simp only [loss, first, project, eval_map, eval_lift₂, List.head?_map]
  cases (c.ordered.eval x).head? <;> rfl

/-- For every predicate and index, matches in the tail plus the contribution of the
first occurrence equal all matches. Transfer to the ordered view and split on the head. -/
theorem conserve :
    c.tail.amount q x + c.loss q x = c.amount q x := by
  rw [ordered_amount, ordered_amount c]
  simp only [loss, first, tail, eval_map]
  cases c.ordered.eval x with
  | nil => rfl
  | cons a xs => cases h : q a <;> simp [h, Bool.toNat]

/-- For every predicate and index, the tail has the original number of matches
minus the contribution of the first occurrence. -/
@[scoped simp] theorem tail_amount :
    c.tail.amount q x = c.amount q x - c.loss q x := by
  have := conserve c q x
  omega

/-- For any projection and index, a projected value occurs exactly when a source
occurrence maps to that value at this index. -/
theorem mem_project (b : B) :
    b ∈ (c.project f).ordered.eval x ↔ ∃ a ∈ c.ordered.eval x, f.eval x a = b := by
  simp [project]

/-- At every index the filtered view contains exactly those original members
passing the predicate at that index. -/
theorem mem_keep (a : A) :
    a ∈ (c.keep p).ordered.eval x ↔ a ∈ c.ordered.eval x ∧ p.eval x a := by
  simp [keep, ofViews]

/-- For every commutative monoid, ordered aggregation agrees with combining
the corresponding contributions in bag order at every index. Apply permutation
invariance to the two views. -/
theorem aggregate_bag (m : Combine B) (comm : ∀ a b, m.add a b = m.add b a) :
    (c.aggregate (f.map fun g a b => m.add (g a) b) m.unit).eval x =
      m.total (c.items.eval x) (f.eval x) := by
  rw [aggregate_ok, eval_map]
  exact m.perm comm (c.same x) _

/-- At every pair of indices with equal original match counts, the remaining
counts agree exactly when the two removed contributions agree. Use additive
conservation to avoid cancellation through truncated subtraction. -/
theorem tail_iff (y : X) (same : c.amount q x = c.amount q y) :
    c.tail.amount q x = c.tail.amount q y ↔ c.loss q x = c.loss q y := by
  have := conserve c q x
  have := conserve c q y
  omega

/-- At any two indices whose ordered lists have the same summary, every query
determined by that summary agrees after any common sequence of edits preserving
summary equality. Apply sufficiency for all future observations to the edit list. -/
theorem reuse {R E : Type} {repr : List A → R} {edit : List A → E → List A}
    {query : List A → B} (read : Summary.Enough repr query) (stable : Summary.Stable repr edit)
    (y : X) (same : repr (c.ordered.eval x) = repr (c.ordered.eval y)) (es : List E) :
    query (es.foldl edit (c.ordered.eval x)) = query (es.foldl edit (c.ordered.eval y)) :=
  congrFun (Summary.minimal read stable _ _ same) es

/-! Open the laws namespace to opt into pipeline simplification.
For example {lean}`fun (v : Collection Bool Nat) => v.tail.count.eval true`
reduces to the original count minus one. -/
end Laws
end BelayFoundations.Deferred.Collection
