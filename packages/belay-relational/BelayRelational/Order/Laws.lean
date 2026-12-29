import BelayRelational.Keys.Laws
import BelayRelational.Order.Partition
import BelayRelational.Order

set_option doc.verso true

/-! Order laws for layouts, observations and tied candidates. -/
namespace Belay.Relational.Order
open BelayFoundations
variable {A B I K : Type} {r : Family I A} {p : BelayFoundations.Order.Strict I}
  {pins : List (BelayFoundations.Order.Pin I)}

namespace Ranking
variable (p : Ranking A)
/-- With decidable comparison, respecting strict precedence is equivalent to every earlier element
preceding every later one under the preorder. Proof sketch. Expand reversed strict edges and cancel
double negation. -/
theorem respects [DecidableRel p.le] (xs : List A) :
    BelayFoundations.Order.Respects p.strict xs ↔ xs.Pairwise p.le := by
  simp [BelayFoundations.Order.Respects, strict]

/-- Every ranking has convex peer classes in its own order. Proof sketch. Use transitivity from the
middle through the last element to the first. -/
theorem peer_convex : p.Convex p.peers :=
  fun _ _ _ ab bc ac => ⟨ab, p.trans bc ac.2⟩

end Ranking

/-- Every legal layout preserves payload multiplicities, even when IDs distinguish equal values. Proof
sketch. Map its occurrence permutation to values. -/
theorem Layout.bag (o : Layout r p pins) : o.view.SameBag r :=
  BelayFoundations.Order.values o.valid.1

/-- For every active ID with decidable equality, the displayed row ID at its first matching position
is that ID. Absent IDs have no guarantee. Proof sketch. Transfer membership along the permutation and
use the index lookup law. -/
theorem Layout.position [DecidableEq I] (o : Layout r p pins) (i : I) (h : i ∈ r.domain.ids) :
    o.view.domain.ids[o.view.domain.ids.idxOf i]? = some i := by
  have lt : o.view.domain.ids.idxOf i < o.view.domain.ids.length := List.idxOf_lt_length_of_mem (o.valid.2.2.1.mem_iff.mpr h)
  rw [List.getElem?_eq_getElem lt, List.getElem_idxOf lt]

/-- For any sorted input, selecting any one label leaves the retained values sorted. Proof sketch.
Restrict the pairwise comparison to the filtered subsequence. -/
theorem sorted_members [DecidableEq K] {q : Ranking A} {xs : List A}
    (h : Sorted q xs) (k : A → K) (c : K) : Sorted q (Keys.members k xs c) :=
  List.Pairwise.filter _ h

variable (q : Ranking A) [DecidableRel q.le]

/-- For any seed permuting the input, the realized payload list is sorted by the given ranking. Proof
sketch. Use totality and transitivity in the merge sort theorem and project to values. -/
theorem realize_sorted (xs : List (Occurrence I A)) (h : xs.Perm r.occurrences) :
    Sorted q (realize q r xs h).view.rows := by
  apply List.pairwise_map.mpr
  have e := List.pairwise_mergeSort
    (le := fun x y : Occurrence I A => decide (q.le x.value y.value))
    (by simp only [decide_eq_true_eq]; exact fun _ _ _ => q.trans)
    (by intro a b; simp [q.total a.value b.value]) xs
  simp only [decide_eq_true_eq] at e
  exact e

/-- If a seed permutes the input and already has sorted payloads, realization returns that exact
occurrence list, including peer order. Proof sketch. Lift sortedness to occurrences and use the fixed
point law of merge sort. -/
theorem realize_fixed (xs : List (Occurrence I A)) (h : xs.Perm r.occurrences)
    (s : Sorted q (xs.map Occurrence.value)) :
    (realize q r xs h).view.occurrences = xs := by
  apply List.mergeSort_of_pairwise
  simp only [decide_eq_true_eq]
  exact List.pairwise_map.mp s

/-- For any pivot, permuting the list preserves the count of strict predecessors. Proof sketch. Take
lengths of the filtered permutation. -/
theorem before_perm {xs ys : List A} (h : xs.Perm ys) (a : A) :
    before q xs a = before q ys a := (h.filter _).length_eq

/-- For any pivot, permuting the list preserves the number of predecessors including peers. Proof
sketch. Filter the permutation by weak precedence and compare lengths. -/
theorem through_perm {xs ys : List A} (h : xs.Perm ys) (a : A) :
    through q xs a = through q ys a := (h.filter _).length_eq

/-- For every sorted list and pivot, the prefix through its last peer equals the filter for values
that can precede it. Proof sketch. Induct on the list. Once the head fails, transitivity excludes
every later row. -/
theorem take_through (xs : List A) (a : A) (s : Sorted q xs) :
    xs.take (through q xs a) = xs.filter (fun x => decide (q.le x a)) := by
  unfold through
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨head,tail⟩ := List.pairwise_cons.mp s
    by_cases h : q.le x a
    · simp [h, ih tail]
    · have e : (xs.filter fun y => decide (q.le y a)) = [] :=
        List.filter_eq_nil_iff.mpr (by
          intro y hy; simp; exact fun t => h (q.trans (head y hy) t))
      simp [h,e]

/-- For every sorted list and pivot, dropping its strict predecessors retains exactly the peers and
successors. Proof sketch. Induct on the list. Once the head qualifies, transitivity includes every
later row. -/
theorem drop_before (xs : List A) (a : A) (s : Sorted q xs) :
    xs.drop (before q xs a) = xs.filter (fun x => decide (q.le a x)) := by
  unfold before
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨head,tail⟩ := List.pairwise_cons.mp s
    by_cases h : q.le a x
    · have all : ∀ y ∈ xs, q.le a y := fun y hy => q.trans h (head y hy)
      have e : (xs.filter fun y => !decide (q.le a y)) = [] :=
        List.filter_eq_nil_iff.mpr (by simpa using all)
      have f : (xs.filter fun y => decide (q.le a y)) = xs :=
        List.filter_eq_self.mpr (by simpa using all)
      simp [h,e,f]
    · specialize ih tail
      simpa [h] using ih

/-- For every sorted list, exact peer key and pivot, the slice between its two rank counts is
precisely its class, empty if absent. Proof sketch. Take through the pivot, show the predecessor count
is unchanged and drop the earlier block. -/
theorem peer_block [DecidableEq K] {k : A → K} (hk : Keys.Exact q.peers k)
    (xs : List A) (a : A) (s : Sorted q xs) :
    slice xs (before q xs a) (through q xs a) = Keys.members k xs (k a) := by
  rw [slice, take_through q xs a s]
  have e : before q (xs.filter fun x => decide (q.le x a)) a = before q xs a := by
    unfold before
    rw [List.filter_filter]
    congr 1
    apply List.filter_congr
    intro x _
    apply Bool.eq_iff_iff.mpr
    simp
    exact fun h => (q.total x a).resolve_right h
  rw [← e, drop_before q _ a (List.Pairwise.filter _ s), List.filter_filter]
  apply List.filter_congr
  intro x _
  apply Bool.eq_iff_iff.mpr
  simp [hk x a]
  exact and_comm

/-- For any two candidates, some answer chooses the requested orientation exactly when its first
candidate can precede the other. Both choices are possible on ties. Proof sketch. Split on the
requested side and both comparisons. Totality rules out two failures. -/
theorem rankTwo_iff (x y : A) (right : Bool) :
    (∃ b, (rankTwo q x y).eval b = right) ↔ if right then q.le y x else q.le x y := by
  have h := q.total x y
  cases right <;> by_cases a : q.le x y <;> by_cases b : q.le y x <;>
    simp_all [rankTwo, Deferred.eval]

/-- The length of any slice is the smaller of the upper bound and list length minus the lower bound,
floored at zero. Proof sketch. Simplify the lengths of take and drop. -/
theorem size (xs : List A) (lo hi : Nat) :
    (slice xs lo hi).length = min hi xs.length - lo := by simp [slice]

/-- At any local position the slice returns the source entry offset by the lower bound if still below
the upper bound, otherwise no entry. Past the source end lookup also fails. Proof sketch. Use the
indexing equations for drop and take. -/
theorem address (xs : List A) (lo hi j : Nat) :
    (slice xs lo hi)[j]? = if lo+j < hi then xs[lo+j]? else none := by
  simp [slice, List.getElem?_take]

/-- Whenever the lower bound is at most the upper, the upper prefix is the lower prefix followed by
the intervening slice. Proof sketch. Split the upper prefix at the lower bound and simplify the nested
prefix. -/
theorem split (xs : List A) {lo hi : Nat} (h : lo ≤ hi) :
    xs.take hi = xs.take lo ++ slice xs lo hi := by
  unfold slice
  have e := List.take_append_drop lo (xs.take hi)
  rw [List.take_take, Nat.min_eq_left h] at e
  exact e.symm

/-- If all rows of the first list pass and all rows of the second fail, filtering any prefix of their
concatenation gives the same prefix of the first list. Proof sketch. Split the prefix over append and
eliminate the two uniform filters. -/
theorem filter_take_blocks {α : Type} (p : α → Bool) (xs ys : List α)
    (hx : ∀ a ∈ xs, p a) (hy : ∀ a ∈ ys, ¬ p a) (n : Nat) :
    ((xs ++ ys).take n).filter p = xs.take n := by
  rw [List.take_append, List.filter_append, List.filter_eq_self.mpr, List.filter_eq_nil_iff.mpr,
    List.append_nil]
  · exact fun a ha => hy a (List.mem_of_mem_take ha)
  · exact fun a ha => hx a (List.mem_of_mem_take ha)

/-- For every offset and length the corresponding slice equals taking that many rows after dropping
the offset. Zero length yields no rows. Proof sketch. Use the list equation commuting take and drop.
-/
theorem page (xs : List A) (d n : Nat) :
    slice xs d (d+n) = (xs.drop d).take n := List.take_drop.symm

/-- For any total projection and both bounds, mapping the slice gives the same list as slicing the
mapped input. Proof sketch. Commute mapping through drop and take. -/
theorem project_slice (xs : List A) (lo hi : Nat) (f : A → B) :
    (slice xs lo hi).map f = slice (xs.map f) lo hi := by simp [slice]

/-- Erasing IDs from any family interval gives the same slice of the payload list. Proof sketch. Apply {name}`project_slice` to the occurrence payload. -/
theorem rows_interval (r : Family I A) (lo hi : Nat) :
    (interval r lo hi).rows = slice r.rows lo hi := project_slice ..

/-- With an exact peer classifier and sorted payloads, the family interval at a pivot equals its
fiber, preserving original IDs even for duplicate values. Proof sketch. Apply the peer block equation
to occurrences ordered by payload, then compare the occurrence lists. -/
theorem peer_interval [DecidableEq K] {k : A → K} (hk : Keys.Exact q.peers k)
    (r : Family I A) (pivot : Occurrence I A) (s : Sorted q r.rows) :
    interval r (before q r.rows pivot.value) (through q r.rows pivot.value) =
      Keys.fiber k r (k pivot.value) := by
  let f := @Occurrence.value I A
  have e := peer_block (q.onKey f) (k := k ∘ f) (fun x y => hk (f x) (f y))
    r.occurrences pivot ((List.pairwise_map (f := f) (R := q.le)).mp s)
  apply Family.ext
  simp only [interval, before, through, Family.rows, List.filter_map, List.length_map]
  exact e

/-- Given an accepted list followed by a rejected list, filtering the prefix through the requested end and skipping the offset gives the requested page of accepted rows. Either block may be empty. Proof sketch. Apply {name}`filter_take_blocks` and the page equation. -/
theorem page_blocks (keep : A → Bool) (xs ys : List A) (hx : ∀ a ∈ xs, keep a)
    (hy : ∀ a ∈ ys, ¬ keep a) (d n : Nat) :
    (((xs ++ ys).take (d+n)).filter keep).drop d = (xs.drop d).take n := by
  rw [filter_take_blocks keep xs ys hx hy]
  exact page xs d n

/-- Switching the Boolean changes the orientation exactly when both candidates are peers. Proof
sketch. Use the four comparison cases and exclude incomparability by totality. -/
theorem rankTwo_sensitive (x y : A) :
    (rankTwo q x y).eval false ≠ (rankTwo q x y).eval true ↔ q.peers.r x y := by
  change _ ↔ q.le x y ∧ q.le y x
  by_cases a : q.le x y <;> by_cases b : q.le y x <;> simp [rankTwo, a, b, Deferred.eval]

/-- On an accepted block followed by a rejected block, filtering the window
is sufficient. Either block may be empty. Proof sketch. Split the drop across append, then filter the prefix of what remains. -/
theorem slice_filter_blocks (keep : A → Bool) (xs ys : List A)
    (hx : ∀ a ∈ xs, keep a) (hy : ∀ a ∈ ys, ¬ keep a) (d n : Nat) :
    windowPage keep (xs ++ ys) d n = (xs.drop d).take n := by
  by_cases zero : n = 0
  · simp [windowPage,cut,zero]
  rw [windowPage,cut,ite_eq_right zero,List.drop_append]
  exact Order.filter_take_blocks keep _ _ (fun a h => hx a (List.mem_of_mem_drop h))
    (fun a h => hy a (List.mem_of_mem_drop h)) _

/-- Every returned row passes the test even on malformed input. Proof sketch. Use membership in the
filtered page. -/
theorem page_present (keep : A → Bool) (xs : List A) (d n : Nat) :
    ∀ a ∈ windowPage keep xs d n, keep a := by
  unfold windowPage
  exact fun _ h => (List.mem_filter.mp h).2

/-- Insert before the first peer or successor in a sorted suffix. -/
private def place (le : A → A → Bool) (x : A) : List A → List A
  | [] => [x]
  | y :: ys => if le x y then x :: y :: ys else y :: place le x ys

/-- Structural sort for reduction of small, concrete claims. -/
def structural (le : A → A → Bool) (xs : List A) := xs.foldr (place le) []

/-- If comparison with the new head fails on the left and succeeds on the right,
insertion places the head at that boundary. Proof sketch. Induct on the left
segment and inspect the first element of the right segment if present. -/
private theorem place_split (le : A → A → Bool) (x : A) (l r : List A)
    (prior : ∀ y ∈ l, (!le x y) = true) (next : ∀ y ∈ r, le x y) :
    place le x (l ++ r) = l ++ x :: r := by
  induction l with
  | nil =>
    cases r with
    | nil => rfl
    | cons y ys => simp [place,next y List.mem_cons_self]
  | cons y ys ih =>
    have e := prior y List.mem_cons_self
    simp only [Bool.not_eq_true'] at e
    simp [place,e,ih (fun z hz => prior z (List.mem_cons_of_mem _ hz))]

/-- Use Lean's stability theorem to obtain equality, including tied values. For any total transitive
Boolean comparator and list, both sorts agree exactly. Proof sketch. Split the sorted suffix where the
new head belongs and recurse. -/
theorem structural_eq (le : A → A → Bool)
    (trans : ∀ a b c, le a b → le b c → le a c)
    (total : ∀ a b, le a b || le b a) (xs : List A) :
    structural le xs = xs.mergeSort le := by
  induction xs with
  | nil => simp [structural]
  | cons a xs ih =>
    obtain ⟨l,r,whole,tail,prior⟩ := List.mergeSort_cons trans total a xs
    have sorted := List.pairwise_mergeSort trans total (a::xs)
    rw [whole] at sorted
    have next := (List.pairwise_cons.mp (List.pairwise_append.mp sorted).2.1).1
    change place le a (structural le xs) = _
    rw [ih,tail,whole,place_split le a l r prior next]

/-- Reduce the physical realization to a structurally recursive term for proofs. For every seed
permuting the input, both occurrence lists agree. Proof sketch. Instantiate stable sort equality with
the ranking. -/
theorem realize_compute (r : Family I A) (xs : List (Occurrence I A)) (h : xs.Perm r.occurrences) :
    (realize q r xs h).view.occurrences =
      structural (fun x y => decide (q.le x.value y.value)) xs := by
  symm
  exact structural_eq _ (by simp only [decide_eq_true_eq]; exact fun _ _ _ => q.trans)
    (by intro a b; simp [q.total a.value b.value]) xs

namespace Peers
/-- The suffix can move its peers but it cannot change their number. Every sorted input stays sorted
for any code. Proof sketch. The insertion position never passes the last peer in the recursively
sorted suffix. -/
theorem sorted (xs : List A) (h : Sorted q xs) (n : Nat) :
    Sorted q (mix q xs n) := by
  induction xs generalizing n with
  | nil => exact .nil
  | cons a xs ih =>
    obtain ⟨first,tail⟩ := List.pairwise_cons.mp h
    let base := through q xs a + 1
    let ys := mix q xs (n / base)
    have s : Sorted q ys := ih tail _
    have p : ys.Perm xs := perm q _ _
    have bound : n % base ≤ through q ys a := by
      rw [through_perm q p]
      exact Nat.le_of_lt_succ (Nat.mod_lt n (Nat.succ_pos _))
    have prior : ∀ x ∈ ys.take (n % base), q.le x a := by
      intro x hx
      have m := (List.take_sublist_take_left bound).subset hx
      rw [take_through q ys a s] at m
      exact of_decide_eq_true (List.mem_filter.mp m).2
    have split := List.pairwise_append.mp
      (show Sorted q (ys.take (n % base) ++ ys.drop (n % base)) by
        rw [List.take_append_drop]; exact s)
    refine List.pairwise_append.mpr ⟨split.1,List.pairwise_cons.mpr ⟨?_,split.2.1⟩,?_⟩
    · exact fun x hx => first x (p.mem_iff.mp (List.mem_of_mem_drop hx))
    · intro x hx y hy
      rcases List.mem_cons.mp hy with rfl | m
      · exact prior x hx
      · exact split.2.2 x hx y m

/-- Every legal order has a code strictly below the product of block factorials on sorted input. For
every source, every sorted permutation is reachable below its computed bound. Proof sketch. Remove the
head from its target position and encode that position as the low digit. -/
theorem complete (xs ys : List A) (h : ys.Perm xs) (s : Sorted q ys) :
    ∃ n, n < ways q xs ∧ mix q xs n = ys := by
  induction xs generalizing ys with
  | nil => exact ⟨0,Nat.zero_lt_one,h.eq_nil.symm⟩
  | cons a xs ih =>
    obtain ⟨l,r,rfl⟩ := List.mem_iff_append.mp (h.mem_iff.mpr List.mem_cons_self)
    have p := (List.perm_middle.symm.trans h).cons_inv
    have sub : (l ++ r).Sublist (l ++ a :: r) :=
      (List.Sublist.cons a (.refl r)).append_left l
    obtain ⟨n,hn,e⟩ := ih _ p (List.Pairwise.sublist sub s)
    have all : l.filter (fun x => decide (q.le x a)) = l :=
      List.filter_eq_self.mpr fun x hx =>
        decide_eq_true ((List.pairwise_append.mp s).2.2 x hx a List.mem_cons_self)
    have lt : l.length < through q xs a + 1 := by
      rw [← through_perm q p]
      simp only [through,List.filter_append,all,List.length_append]
      omega
    let b := through q xs a + 1
    refine ⟨l.length + b * n,?_,?_⟩
    · calc
        _ < b + b * n := Nat.add_lt_add_right lt _
        _ = b * (n + 1) := by rw [Nat.mul_succ,Nat.add_comm]
        _ ≤ ways q (a :: xs) := Nat.mul_le_mul_left b hn
    · simp only [mix,b,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt lt,
        Nat.add_mul_div_left _ _ (Nat.succ_pos _),Nat.div_eq_of_lt lt,Nat.zero_add,e,
        List.take_left,List.drop_left]

/-- Expose the decoded occurrences for calculation without unfolding
layout proofs. Proof sketch. Project the view from the layout constructor. -/
theorem arrange_view (r : Family I A) (n : Nat) :
    (arrange q r n).view.occurrences =
      mix (q.onKey Occurrence.value) (base q r).view.occurrences n := rfl

/-- For every input and natural code the decoded view permutes whole
occurrences and its payloads are sorted. No bound on the code is required.
Proof sketch. Use layout validity for permutation, then apply sortedness
of the decoder to the stably sorted base. -/
theorem legal (r : Family I A) (n : Nat) :
    (arrange q r n).view.occurrences.Perm r.occurrences ∧
    Sorted q ((arrange q r n).view.occurrences.map Occurrence.value) := by
  refine ⟨(arrange q r n).valid.1,List.pairwise_map.mpr ?_⟩
  rw [arrange_view]
  apply sorted (q.onKey Occurrence.value)
  exact (List.pairwise_map (f := Occurrence.value) (R := q.le)).mp
    (realize_sorted q r.occurrences (.refl _))

/-- A list arises from a code below the input bound exactly when it
permutes the input occurrences and has sorted payloads. The empty input
admits the empty list at code zero. Proof sketch. Apply the forward law
for any code. For the converse use completeness relative to the stable base. -/
theorem arrange_iff (r : Family I A) (ys : List (Occurrence I A)) :
    (∃ n, n < bound q r ∧ (arrange q r n).view.occurrences = ys) ↔
      ys.Perm r.occurrences ∧ Sorted q (ys.map Occurrence.value) := by
  constructor
  · rintro ⟨n,_,rfl⟩
    exact legal q r n
  · rintro ⟨p,s⟩
    simp only [arrange_view]
    exact complete (q.onKey Occurrence.value) _ _ (p.trans (base q r).valid.1.symm)
      ((List.pairwise_map (f := Occurrence.value) (R := q.le)).mp s)

end Peers

end Belay.Relational.Order
