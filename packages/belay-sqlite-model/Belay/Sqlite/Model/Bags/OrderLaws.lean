module

public import Belay.Sqlite.Model.Bags.Orders
import Belay.Core.Symbolic
import all Belay.Sqlite.Model.Bags.Ranked

public section

set_option doc.verso true

/-! Indexed orders enumerate exactly the same possibilities as list permutations. -/

namespace Belay.Sqlite.Model.Bags

open Belay.Core.Symbolic

/-- For every element type, list and natural index, the result of
{name}`orderAt` at that index is a permutation ({name}`List.Perm`) of the
list. This includes indices beyond the number of orders.
Proof sketch: insert the head into the recursively permuted tail, then
move it to the front to recover the input up to permutation. -/
theorem orderAt_perm {α : Type} (xs : List α) (i : Nat) : (orderAt xs i).Perm xs := by
  induction xs generalizing i with
  | nil => exact List.Perm.refl _
  | cons a xs ih =>
    rw [orderAt]
    split
    · exact List.Perm.refl _
    · apply List.Perm.trans List.perm_middle
      rw [List.take_append_drop]
      exact List.Perm.cons _ (ih _)

/-- For every element type and lists {lit}`xs` and {lit}`ys`, suppose
{lit}`ys` is a permutation ({name}`List.Perm`) of {lit}`xs`. Some natural
index strictly below {name}`orderCount` of the length of {lit}`xs` gives
{lit}`ys` when passed to {name}`orderAt` with {lit}`xs`. If the lists
are unrelated by permutation, this implication requires nothing.
Proof sketch: remove the head from its position in the target order.
Encode the index of the remaining order and that position as quotient
and remainder. -/
theorem orderAt_covers {α : Type} {xs ys : List α} (perm : ys.Perm xs) :
    ∃ i < orderCount xs.length, orderAt xs i = ys := by
  induction xs generalizing ys with
  | nil =>
    cases List.Perm.eq_nil perm
    exact ⟨0, by exact Nat.zero_lt_succ _, rfl⟩
  | cons a xs ih =>
    obtain ⟨tail, ht, hm⟩ := List.mem_flatMap.mp (mem_permutationsOf.mpr perm)
    have h := mem_permutationsOf.mp ht
    obtain ⟨l,r,rfl,rfl⟩ := mem_insertEverywhere.mp hm
    obtain ⟨j,hj,horder⟩ := ih h
    have size := h.length_eq
    rw [List.length_append] at size
    have small : l.length < xs.length.succ := by omega
    refine ⟨l.length + xs.length.succ * j, ?_, ?_⟩
    · rw [List.length_cons, orderCount]
      have := Nat.mul_le_mul_left xs.length.succ hj
      rw [Nat.mul_succ] at this
      omega
    · rw [orderAt]
      split
      · rename_i hz
        have zero : xs.length.succ * j = 0 := by omega
        have j0 : j = 0 := (Nat.mul_eq_zero.mp zero).resolve_left (by omega)
        have l0 : l = [] := List.length_eq_zero_iff.mp (by omega)
        subst l j
        cases xs <;> simp [orderAt] at horder ⊢ <;> simp [← horder]
      · rw [Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt small, Nat.zero_add,
            Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt small, horder]
        simp

/-- For any accumulator and answer types, index function {lit}`atIndex`,
consumer {lit}`accept` returning a {name}`Step`, starting index {lit}`i`,
length {lit}`count`, budget and initial accumulator {lit}`acc`,
{name}`foldIndices` gives the same {name}`Progress` as {name}`foldAnswers`
on {name}`List.range'` starting at {lit}`i` with {lit}`count` indices.
The probe wraps each result of {lit}`atIndex` in {name}`some`. Both folds
use the same consumer, budget and initial accumulator.
Proof sketch: induct on the count, splitting on the budget and the
consumer's first answer. -/
theorem foldIndices_eq {A B : Type} (atIndex : Nat → B) (accept : A → B → Step A)
    (i count budget : Nat) (acc : A) :
    foldIndices atIndex accept i count budget acc =
      foldAnswers (fun j => some (atIndex j)) accept (List.range' i count) budget acc := by
  induction count generalizing i budget acc with
  | zero => simp [foldIndices, List.range', foldAnswers]
  | succ n ih =>
    cases budget with
    | zero => simp [foldIndices, List.range', foldAnswers]
    | succ k =>
      simp only [foldIndices, List.range', foldAnswers]
      cases accept acc (atIndex i) <;> simp [ih]

/-- For any element type and lists {lit}`xs` and {lit}`ys`, map
{name}`orderAt` for {lit}`xs` over the {name}`List.range'` starting at
zero with length {name}`orderCount` of the length of {lit}`xs`. The
result of {name}`List.map` contains {lit}`ys` if and only if {lit}`ys`
is a permutation ({name}`List.Perm`) of {lit}`xs`.
Proof sketch: apply {name}`orderAt_perm` and {name}`orderAt_covers`
with the exact bounds of the range. -/
theorem orders_iff {α : Type} (xs ys : List α) :
    ys ∈ (List.range' 0 (orderCount xs.length)).map (orderAt xs) ↔ ys.Perm xs := by
  rw [List.mem_map]
  constructor
  · rintro ⟨i, _, rfl⟩
    exact orderAt_perm _ _
  · intro h
    obtain ⟨i,hi,eq⟩ := orderAt_covers h
    exact ⟨i, by simp [hi], eq⟩

/-- For every element type, input list and budget, the result of
{name}`collectOrders` satisfies both conditions.

* Its {name}`Progress.evidence` equals the result of {name}`List.map`
  with {name}`orderAt` for the input list on the following indices.
  Start {name}`List.range'` at zero with length {name}`orderCount` of the
  input length. Use {name}`List.take` with the budget on this range.
* Its {name}`Progress.reason` equals {name}`Stop.exhausted` if and only
  if {name}`orderCount` of the input length is at most the budget.

Proof sketch: substitute {name}`foldIndices_eq` and apply {name}`collect_spec`. -/
theorem collectOrders_spec {α : Type} (xs : List α) (budget : Nat) :
    let p := collectOrders xs budget
    p.evidence = ((List.range' 0 (orderCount xs.length)).take budget).map (orderAt xs) ∧
    (p.reason = .exhausted ↔ orderCount xs.length ≤ budget) := by
  unfold collectOrders foldOrders
  rw [foldIndices_eq]
  have h := collect_spec (fun i => some (orderAt xs i)) (List.range' 0 (orderCount xs.length)) budget
  simpa [collect, Function.comp_def] using And.intro h.1 h.2.2

/-- For any element type, lists {lit}`xs` and {lit}`ys` and any budget,
if the {name}`Progress.evidence` of {name}`collectOrders` on {lit}`xs`
with that budget contains {lit}`ys`, then {lit}`ys` is a permutation
({name}`List.Perm`) of {lit}`xs`. No conclusion follows for an absent
list. Proof sketch: use {name}`collectOrders_spec` to obtain the index,
then apply {name}`orderAt_perm`. -/
theorem collectOrders_sound {α : Type} (xs ys : List α) (budget : Nat)
    (h : ys ∈ (collectOrders xs budget).evidence) : ys.Perm xs := by
  rw [(collectOrders_spec xs budget).1] at h
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp h
  exact orderAt_perm _ _

/-- For any element type, lists {lit}`xs` and {lit}`ys` and any budget,
suppose {name}`collectOrders` on {lit}`xs` with that budget returns
{name}`Progress.reason` equal to {name}`Stop.exhausted`. Then its
{name}`Progress.evidence` contains {lit}`ys` if and only if {lit}`ys`
is a permutation ({name}`List.Perm`) of {lit}`xs`. Any other reason
imposes no requirement here.
Proof sketch: {name}`collectOrders_spec` makes the prefix the full range.
Apply {name}`orders_iff`. -/
theorem collectOrders_iff {α : Type} (xs ys : List α) (budget : Nat)
    (h : (collectOrders xs budget).reason = .exhausted) :
    ys ∈ (collectOrders xs budget).evidence ↔ ys.Perm xs := by
  have bound := (collectOrders_spec xs budget).2.mp h
  rw [(collectOrders_spec xs budget).1, List.take_of_length_le (by simpa using bound)]
  exact orders_iff _ _

end Belay.Sqlite.Model.Bags
