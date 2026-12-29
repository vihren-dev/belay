import BelayRelational.Order.Laws

set_option doc.verso true

/-! Compare peer permutations with a decoder that permutes all occurrences before sorting. -/
namespace DynamicClient
open BelayFoundations Belay.Relational
variable {A I : Type}

/-- Decode one mixed-radix digit per insertion. No comparison on elements. -/
def seed : List A → Nat → List A
  | [], _ => []
  | a :: xs, n =>
    let base := xs.length + 1
    let tail := seed xs (n / base)
    let i := n % base
    tail.take i ++ a :: tail.drop i

/-- Every input occurrence is kept exactly once, even with repeated values. -/
theorem seed_perm (xs : List A) (n : Nat) : (seed xs n).Perm xs := by
  induction xs generalizing n with
  | nil => exact .nil
  | cons a xs ih =>
    rw [seed]
    refine List.perm_middle.trans (.cons a ?_)
    rw [List.take_append_drop]
    exact ih _

/-- Remove the first source element from its target position, encode the
remaining permutation and record that position as the low digit. -/
theorem seed_complete (xs ys : List A) (h : ys.Perm xs) : ∃ n, seed xs n = ys := by
  induction xs generalizing ys with
  | nil => exact ⟨0,h.eq_nil.symm⟩
  | cons a xs ih =>
    obtain ⟨l,r,rfl⟩ := List.mem_iff_append.mp (h.mem_iff.mpr List.mem_cons_self)
    have tail := (List.perm_middle.symm.trans h).cons_inv
    obtain ⟨n,e⟩ := ih _ tail
    have len := tail.length_eq
    rw [List.length_append] at len
    have lt : l.length < xs.length + 1 := by omega
    refine ⟨l.length + (xs.length + 1) * n, ?_⟩
    simp only [seed,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt lt,
      Nat.add_mul_div_left _ _ (Nat.succ_pos _),Nat.div_eq_of_lt lt,Nat.zero_add,e,
      List.take_left,List.drop_left]

variable (q : Order.Ranking A) [DecidableRel q.le]

/-- One complete layout, avoiding potentially cyclic pairwise orientation bits. -/
def arrange (r : Family I A) (n : Nat) :=
  Order.realize q r (seed r.occurrences n) (seed_perm _ _)

/-- The reference order semantics for a list of occurrence witnesses. -/
def Legal (r : Family I A) (ys : List (Occurrence I A)) :=
  ys.Perm r.occurrences ∧ Order.Sorted q (ys.map Occurrence.value)

/-- The image is exactly the sorted permutations. No assumption on tie sizes. -/
theorem arrange_iff (r : Family I A) (ys : List (Occurrence I A)) :
    (∃ n, (arrange q r n).view.occurrences = ys) ↔ Legal q r ys := by
  constructor
  · rintro ⟨n,rfl⟩
    exact ⟨(arrange q r n).valid.1,Order.realize_sorted q _ (seed_perm _ _)⟩
  · rintro ⟨h,s⟩
    obtain ⟨n,rfl⟩ := seed_complete _ _ h
    exact ⟨n,Order.realize_fixed q _ (seed_perm _ _) s⟩

end DynamicClient
