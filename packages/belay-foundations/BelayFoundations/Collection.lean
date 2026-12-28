import BelayFoundations.Deferred
import BelayFoundations.Math.Indexed
import BelayFoundations.Math.ListModel

set_option doc.verso true

namespace BelayFoundations
namespace Deferred
variable {X A B : Type}
/-- Carry knowledge separately for the ordered and unordered views. -/
structure Collection (X A : Type) where
  /-- The realized enumeration, used for position-sensitive observations. -/
  ordered : Deferred X (List A)
  /-- A possibly cheaper enumeration for permutation-invariant observations. -/
  items : Deferred X (List A)
  /-- At every index the two lists are permutations, including duplicates. -/
  same : ∀ x, (ordered.eval x).Perm (items.eval x)

  /-- Number of occurrences, possibly known before either enumeration. -/
  cardinality : Deferred X Nat
  /-- At every index the stored count equals the length of the ordered view. -/
  correct : ∀ x, cardinality.eval x = (ordered.eval x).length

namespace Collection

/-- Infer the count from the bag when no stronger information is available. -/
def ofViews (ordered items : Deferred X (List A))
    (same : ∀ x, (ordered.eval x).Perm (items.eval x)) : Collection X A :=
  ⟨ordered, items, same, items.map List.length, by
    intro x
    rw [eval_map, (same x).length_eq]⟩

/-- Derive both secondary views directly when only the ordered list is available. -/
def ofList (xs : Deferred X (List A)) : Collection X A :=
  ofViews xs xs fun _ => .refl _

/-- Retain the source bag without computing the permutation. -/
def shuffled (xs : List A) (f : X → List A) (h : ∀ x, (f x).Perm xs) : Collection X A :=
  ofViews (.pending f) (.known xs) h

/-- Defer only the views that need the choice or predicate. -/
def keep (v : Collection X A) (p : Deferred X (A → Bool)) : Collection X A :=
  ofViews (lift₂ List.filter p v.ordered) (lift₂ List.filter p v.items) (by
    intro x
    simp only [eval_lift₂]
    exact (v.same x).filter _)

/-- Counting ignores order. -/
def count (v : Collection X A) := v.cardinality

/-- At every index the count evaluates to the ordered length by the stored agreement proof. -/
theorem eval_count (v : Collection X A) (x : X) :
    v.count.eval x = (v.ordered.eval x).length := v.correct x

/-- Dropping the head can obscure membership while preserving known length. -/
def tail (v : Collection X A) : Collection X A :=
  let rest := v.ordered.map List.tail
  ⟨rest, rest, fun _ => .refl _, v.count.map (· - 1), by
    intro x
    simp [rest, eval_count]⟩

/-- Removing the first element decrements every deferred count, stopping at zero. -/
@[simp] theorem count_tail (v : Collection X A) :
    v.tail.count = v.count.map (· - 1) := rfl

/-- Removing the first element takes the tail of the ordered view for any collection. -/
@[simp] theorem ordered_tail (v : Collection X A) :
    v.tail.ordered = v.ordered.map List.tail := rfl

/-- The first element must follow the actual order. -/
def first (v : Collection X A) := v.ordered.map List.head?

/-- At every index the filtered count equals the length of the ordered list filtered there. -/
theorem count_keep (v : Collection X A) (p : Deferred X (A → Bool)) (x : X) :
    ((v.keep p).count).eval x = ((v.ordered.eval x).filter (p.eval x)).length := by
  rw [eval_count]
  simp [keep, ofViews]

/-- For every shuffle of a fixed list and every fixed predicate, filtering gives
a known count equal to the filtered source length. -/
theorem known_count (xs : List A) (f : X → List A) (h : ∀ x, (f x).Perm xs) (p : A → Bool) :
    ((shuffled xs f h).keep (.known p)).count = .known (xs.filter p).length := rfl

/-- Project every occurrence and keep even a known count for an unknown projection. -/
def project (v : Collection X A) (f : Deferred X (A → B)) : Collection X B where
  ordered := lift₂ List.map f v.ordered
  items := lift₂ List.map f v.items
  same x := by simp only [eval_lift₂]; exact (v.same x).map _
  cardinality := v.count
  correct x := by simp [eval_count]

/-- Test membership of a possibly uncertain value against the unordered view. -/
def contains [DecidableEq A] (v : Collection X A) (a : Deferred X A) : Deferred X Bool :=
  lift₂ List.contains v.items a

/-- Retain all copies of the queried value, even if a projection introduced duplicates. -/
def multiplicity [DecidableEq A] (v : Collection X A) (a : Deferred X A) : Deferred X Nat :=
  lift₂ List.count a v.items

/-- Ordered aggregation allows noncommutative operations, such as concatenation.
The step and input are evaluated at the same index. -/
def aggregate (v : Collection X A) (step : Deferred X (A → B → B)) (z : B) : Deferred X B :=
  lift₂ (fun f xs => xs.foldr f z) step v.ordered

/-- At every index the Boolean membership result exactly reports membership in
the realized order. The permutation proof transfers membership. -/
theorem contains_ok [DecidableEq A] (v : Collection X A) (a : Deferred X A) (x : X) :
    (v.contains a).eval x ↔ a.eval x ∈ v.ordered.eval x := by
  simp [contains, (v.same x).mem_iff]

/-- At every index the deferred multiplicity counts occurrences in the realized order. -/
theorem multiplicity_ok [DecidableEq A] (v : Collection X A) (a : Deferred X A) (x : X) :
    (v.multiplicity a).eval x = ListModel.bag (v.ordered.eval x) (a.eval x) := by
  rw [multiplicity, eval_lift₂]
  exact ((v.same x).count_eq _).symm

/-- At every index aggregation folds the realized order using that index's step function.
Unfold {name}`aggregate` and apply {name}`eval_lift₂` to both deferred inputs. -/
theorem aggregate_ok (v : Collection X A) (step : Deferred X (A → B → B)) (z : B) (x : X) :
    (v.aggregate step z).eval x = (v.ordered.eval x).foldr (step.eval x) z :=
  eval_lift₂ _ _ _ _

/-! Use {name}`ofList` by default, for example
{lean}`ofList (known [1,1,2] : Deferred Bool (List Nat))`.
Use {name}`shuffled` to retain known membership under uncertain ordering. -/
end Collection
end Deferred
end BelayFoundations
