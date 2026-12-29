import BelayRelational.Order.Page
import BelayRelational.Finite
import BelayFoundations.Deferred

set_option doc.verso true

/-! Legal occurrence layouts and independent comparison policies. -/
namespace Belay.Relational.Order
open BelayFoundations
variable {A B I : Type}

/-- A total preorder. For example compare employees by salary alone to allow equal salaries. Include
an ID only when ties must be resolved. -/
structure Ranking (A : Type) where
  /-- Decide semantically whether the first value can precede the second, including equality. -/
  le : A → A → Prop
  /-- For any two values at least one orientation is allowed. Both orientations may hold. -/
  total : ∀ a b, le a b ∨ le b a
  /-- For every triple, if the first can precede the second and the second can precede the third, the
  first can precede the third. -/
  trans : ∀ {a b c}, le a b → le b c → le a c

namespace Ranking
variable (p : Ranking A)

/-- Tie two values when each can precede the other. For example two distinct employees may earn the
same salary. -/
def peers : Setoid A where
  r x y := p.le x y ∧ p.le y x
  iseqv := by
    refine ⟨fun a => ?_, fun h => h.symm, fun h g => ⟨p.trans h.1 g.1, p.trans g.2 h.2⟩⟩
    have h := (p.total a a).elim id id
    exact ⟨h,h⟩

/-- Derive strict precedence by excluding the reverse orientation. Peers have no strict edge. -/
def strict [DecidableRel p.le] : BelayFoundations.Order.Strict A where
  lt a b := decide (¬ p.le b a)
  irrefl a := by simp [(p.peers.iseqv.refl a).1]
  trans := by
    intro a b c
    simp only [decide_eq_true_eq]
    intro ab bc ca
    exact ab (p.trans ((p.total b c).resolve_right bc) ca)

/-- For every ordered triple, if its endpoints share a class then the middle belongs to it too.
Triples with unrelated endpoints impose no condition. -/
def Convex (s : Setoid A) :=
  ∀ a b c, p.le a b → p.le b c → s.r a c → s.r a b

/-- Compare rows by a projected value, for example the first coordinate of each pair. The other fields
cannot break ties. -/
def onKey (f : B → A) : Ranking B where
  le x y := p.le (f x) (f y)
  total x y := p.total (f x) (f y)
  trans := p.trans

/-- Decide projected comparisons with the original decision procedure. No row equality test is
required. -/
instance [DecidableRel p.le] (f : B → A) : DecidableRel (p.onKey f).le :=
  fun x y => inferInstanceAs (Decidable (p.le (f x) (f y)))

end Ranking

/-- A realized occurrence order with ID constraints. Use free precedence and no pins for an
unrestricted permutation. -/
structure Layout (r : Family I A) (p : BelayFoundations.Order.Strict I)
    (pins : List (BelayFoundations.Order.Pin I)) where
  /-- The chosen enumeration, including every original ID and payload. -/
  view : Family I A
  /-- The occurrence list permutes the input, its IDs respect precedence and every pin holds. Empty
  pins impose no positions. -/
  valid : ListModel.ValidOrder r.occurrences view.occurrences p pins

/-- Package a supplied permutation with proof of precedence and all requested pins. Use an empty pin
list when no positions are fixed. -/
def layout (r : Family I A) (xs : List (Occurrence I A)) (h : xs.Perm r.occurrences)
    (p : BelayFoundations.Order.Strict I) (pins : List (BelayFoundations.Order.Pin I))
    (ok : BelayFoundations.Order.Respects p (xs.map Occurrence.key))
    (fixed : BelayFoundations.Order.Pinned pins (xs.map Occurrence.key)) : Layout r p pins :=
  ⟨⟨xs,(h.map Occurrence.key).symm.nodup r.unique⟩,⟨h,r.unique,h.map _,ok,fixed⟩⟩

/-- Every earlier payload can precede every later one. Empty and singleton lists satisfy this for
every ranking. -/
def Sorted (q : Ranking A) (xs : List A) := xs.Pairwise q.le

/-- Stably sort a seed permutation by payload. Use the original enumeration to break peers in
encounter order. The result has no extra ID constraints. -/
def realize (q : Ranking A) [DecidableRel q.le] (r : Family I A)
    (xs : List (Occurrence I A)) (h : xs.Perm r.occurrences) :
    Layout r BelayFoundations.Order.free [] :=
  layout r (xs.mergeSort fun x y => decide (q.le x.value y.value))
    ((List.mergeSort_perm _ _).trans h) _ _ (by
      simp [BelayFoundations.Order.Respects, BelayFoundations.Order.free]
      exact List.pairwise_of_forall (by simp))
    (by simp [BelayFoundations.Order.Pinned])

/-- Count strict predecessors of a pivot, including when the pivot is absent. Add one for a present
row's one-based rank. -/
def before (q : Ranking A) [DecidableRel q.le] (xs : List A) (a : A) :=
  (xs.filter fun x => decide (¬ q.le a x)).length

/-- Count values preceding or tied with the pivot. On sorted input this is the exclusive end of its
peer block. -/
def through (q : Ranking A) [DecidableRel q.le] (xs : List A) (a : A) :=
  (xs.filter fun x => decide (q.le x a)).length

/-- Take the half-open interval between two zero-based bounds, clipping at the end. Crossed bounds
give an empty list. -/
def slice (xs : List A) (lo hi : Nat) := (xs.take hi).drop lo

/-- Preserve original occurrence IDs in a clipped interval. Use zero as the start for a prefix. -/
def interval (r : Family I A) (lo hi : Nat) : Family I A where
  occurrences := slice r.occurrences lo hi
  unique := r.unique.sublist (((List.drop_sublist lo _).trans
    (List.take_sublist hi r.occurrences)).map Occurrence.key)

/-- A true result puts the right candidate first. Only peers consult the supplied Boolean. Use false
for left-first ties. -/
def rankTwo (q : Ranking A) [DecidableRel q.le] (x y : A) : Deferred Bool Bool :=
  if q.le x y then
    if q.le y x then .pending id else .known false
  else .known true

/-! For example, {assert}`slice [10,20,30] 1 3 = [20,30]`. -/

variable (q : Ranking A) [DecidableRel q.le]

namespace Peers
/-- For sorted input the radices within a block of size m are m down to 1. The empty list has one
code. -/
def ways : List A → Nat
  | [] => 1
  | a :: xs => (through q xs a + 1) * ways xs

/-- Decode one position per row. On sorted inputs a singleton block consumes no information.
Code zero retains input
order. -/
def mix : List A → Nat → List A
  | [], _ => []
  | a :: xs, n =>
    let base := through q xs a + 1
    let tail := mix xs (n / base)
    let i := n % base
    tail.take i ++ a :: tail.drop i

/-- Each row occurs with its original multiplicity. For any input and code the result permutes the
input. Proof sketch. Move each inserted head to the front by permutation and apply induction. -/
theorem perm (xs : List A) (n : Nat) : (mix q xs n).Perm xs := by
  induction xs generalizing n with
  | nil => exact .nil
  | cons a xs ih =>
    rw [mix]
    refine List.perm_middle.trans (.cons a ?_)
    rw [List.take_append_drop]
    exact ih _

/-- Initial order before permuting peers, using the existing stable sort. -/
def base (r : Family I A) := realize q r r.occurrences (.refl _)

/-- Count the codes needed for this particular input. For three peers there are six codes. -/
def bound (r : Family I A) :=
  ways (q.onKey Occurrence.value) (base q r).view.occurrences

/-- Realize one sorted layout from a natural code. Zero keeps the stable
base order. All codes preserve the occurrence permutation, including on
empty input. The free order has no pins. Use the sortedness law for the
ranking guarantee. -/
def arrange (r : Family I A) (n : Nat) : Layout r BelayFoundations.Order.free [] :=
  layout r (mix (q.onKey Occurrence.value) (base q r).view.occurrences n)
    ((perm _ _ n).trans (base q r).valid.1) _ _ (by
      simp [BelayFoundations.Order.Respects,BelayFoundations.Order.free]
      exact List.pairwise_of_forall (by simp))
    (by simp [BelayFoundations.Order.Pinned])

end Peers

end Belay.Relational.Order
