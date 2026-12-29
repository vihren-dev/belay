import BelayRelational.Order.Laws
import Belay.Sqlite.Model.Bags

set_option doc.verso true

/-! Prove that family operations and peer layouts agree with SQLite bags and ranked pages. -/
namespace RelationalTests.SqliteBridge
open Belay.Relational Belay.Sqlite.Model.Bags
open BelayFoundations (Occurrence)
variable {I J A B K : Type}

/-- Identity erasure connects occurrence families and SQLite quotient bags. -/
def erase (r : Family I A) := Bag.ofList r.rows

/-- Equality in the quotient is exactly the relational bag observation. -/
theorem erase_iff (r : Family I A) (s : Family J A) :
    erase r = erase s ↔ r.SameBag s := Bag.ofList_eq_iff

/-- Foundations multiplicities and quotient equality express the same test. -/
theorem counts [DecidableEq A] (r : Family I A) (s : Family J A) :
    erase r = erase s ↔ BelayFoundations.ListModel.bag r.rows = BelayFoundations.ListModel.bag s.rows :=
  (erase_iff r s).trans (Family.sameBag_iff r s)

/-- Projection commutes with the observation. -/
theorem project (r : Family I A) (f : A → B) :
    erase (r.project f) = (erase r).map f := by simp [erase]

/-- Selection keeps every matching duplicate. -/
theorem select (r : Family I A) (p : A → Bool) :
    erase (r.select p) = (erase r).filter p := by simp [erase]

/-- The two sum tags can be forgotten when observing bag union. -/
theorem unionAll (r : Family I A) (s : Family J A) :
    erase (r.unionAll s) = erase r ++ erase s := by simp [erase]

/-- Reuse the existing SQLite flatMap law on payload-only expansions. -/
theorem expand (r : Family I A) (f : A → Family J B) :
    erase (r.bind f) = (erase r).flatMap (fun x => erase (f x)) := by
  rw [erase,Family.rows_bind]
  exact (Bag.flatMap_ofList_ofList (fun x => (f x).rows) r.rows).symm

/-- When identity matters, expand the bag of entire occurrences. -/
theorem dependent (r : Family I A) {D : I → Type} (f : ∀ i, A → Family (D i) B) :
    erase (r.extend f) =
      (Bag.ofList r.occurrences).flatMap (fun x => erase (f x.key x.value)) := by
  rw [erase,Family.rows_extend]
  exact (Bag.flatMap_ofList_ofList _ _).symm

/-- SQL comparisons can preserve the original occurrence through equal payloads. -/
def cmp (q : Order.Ranking A) [DecidableRel q.le] (x y : Occurrence I A) :=
  decide (q.le x.value y.value)

variable (q : Order.Ranking A) [DecidableRel q.le] (r : Family I A)

/-- Use the SQLite ranked bag representation of an order with unresolved ties. -/
def blocks := (Ranked.rankLists (cmp q) r.occurrences).map Bag.ofList

/-- All and only sorted permutations are permitted by SQLite's ranked bags. -/
theorem arrangements (ys : List (Occurrence I A)) :
    Ranked.arrange (blocks q r) ys ↔ ys.Perm r.occurrences ∧ Order.Sorted q (ys.map Occurrence.value) := by
  have total : ∀ x y : Occurrence I A, cmp q x y || cmp q y x := by
    intro x y; simp [cmp,q.total x.value y.value]
  have trans : ∀ x y z : Occurrence I A, cmp q x y → cmp q y z → cmp q x z := by
    simp only [cmp,decide_eq_true_eq]
    exact fun _ _ _ => q.trans
  rw [blocks,Ranked.arrange_rankLists _ total trans]
  simp only [Order.Sorted,List.pairwise_map,cmp,decide_eq_true_eq]

/-- Resolve all legal pages by a single bounded peer code per input. The
existing window theorem handles both cuts, including cuts inside peers. -/
theorem pages (d n : Nat) (ys : List (Occurrence I A)) :
    (Ranked.window d (some n) (blocks q r) >>= Ranked.arrange) ys ↔
      ∃ t, t < Order.Peers.bound q r ∧ ys = Order.slice (Order.Peers.arrange q r t).view.occurrences d (d+n) := by
  rw [Ranked.window_arrange]
  change (∃ xs, Ranked.arrange (blocks q r) xs ∧ ys = slice d (some n) xs) ↔ _
  constructor
  · rintro ⟨xs,h,rfl⟩
    obtain ⟨t,lt,rfl⟩ := (Order.Peers.arrange_iff q r xs).mpr ((arrangements q r xs).mp h)
    exact ⟨t,lt,(Order.page _ _ _).symm⟩
  · rintro ⟨t,_,rfl⟩
    exact ⟨_,(arrangements q r _).mpr (Order.Peers.legal q r t),Order.page _ _ _⟩

end RelationalTests.SqliteBridge
