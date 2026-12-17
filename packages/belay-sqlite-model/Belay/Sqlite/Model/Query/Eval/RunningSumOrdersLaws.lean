module

import all Belay.Sqlite.Model.Query.Calm.SumCertain
import all Belay.Sqlite.Model.Query.Eval.RunningSumRangeLaws
public import Belay.Sqlite.Model.Query.Calm.SumCertain
public import Belay.Sqlite.Model.Query.Eval.RunningSumRangeLaws

public section

set_option doc.verso true

/-!
# Which arrangements of a list leave a range

The rows of a list have integer weights, and a running sum adds the weights in the order of the
list. Over all arrangements of the rows, exactly one of three cases holds: no arrangement leaves
the range, each arrangement leaves it, or some do and some do not. {lit}`rangeExit` decides the
case from three sums, and {lit}`rangeExit_eq_iff` proves that it gives the case that holds, when
the start and each weight are in the range. This file has no SQL types.
-/

namespace Belay.Sqlite.Model

variable {α : Type}

/-- For all bounds, start, weight function and list {lit}`rows`: each arrangement of {lit}`rows`
keeps each running sum of its weights from {lit}`start` in the range if and only if {lit}`start`
plus the {name}`negativePart` of the weights is at least {lit}`low` and {lit}`start` plus the
{name}`positivePart` is at most {lit}`high`. No premise on the weights is necessary.
Proof sketch: the two parts bound each running sum ({name}`staysWithin_of_parts`); the arrangement
with the positive weights first reaches the positive part, and the arrangement with the negative
weights first reaches the negative part. -/
theorem staysWithin_each_iff (low high start : Int) (weight : α → Int) (rows : List α) :
    (∀ arranged : List α, arranged.Perm rows → StaysWithin low high start (arranged.map weight)) ↔
      low ≤ start + negativePart (rows.map weight) ∧
        start + positivePart (rows.map weight) ≤ high := by
  constructor
  · intro each
    have upper := each _ (List.filter_append_perm (fun a => decide (0 < weight a)) rows)
    have lower := each _ (List.filter_append_perm (fun a => decide (weight a < 0)) rows)
    rw [List.map_append] at upper lower
    have upper := upper.append_sum
    have lower := lower.append_sum
    simp only [positivePart, negativePart, List.filter_map]
    exact ⟨lower.1, upper.2⟩
  · rintro ⟨lower, upper⟩ arranged p
    obtain ⟨positive, negative⟩ := parts_perm (p.map weight)
    exact staysWithin_of_parts low high _ start (by omega) (by omega)

/-- For each weight function and list {lit}`rows`: if each weight is at least zero, the sum of the
weights is at least zero; if each weight is at most zero, the sum is at most zero. Proof sketch:
induction on the list. -/
private theorem sum_map_sign (weight : α → Int) (rows : List α) :
    ((∀ a ∈ rows, 0 ≤ weight a) → 0 ≤ (rows.map weight).sum) ∧
      ((∀ a ∈ rows, weight a ≤ 0) → (rows.map weight).sum ≤ 0) := by
  induction rows with
  | nil => simp
  | cons x rest ih =>
    simp only [List.mem_cons, forall_eq_or_imp, List.map_cons, List.sum_cons]
    exact ⟨fun ⟨first, later⟩ => by have := ih.1 later; omega,
      fun ⟨first, later⟩ => by have := ih.2 later; omega⟩

/-- The greedy arrangement. For all bounds, weight function, number {lit}`n`, list {lit}`rows` of
length {lit}`n` and start: if each weight is in the range, the start is in the range, and the start
plus the sum of the weights is in the range, then some arrangement of {lit}`rows` keeps each
running sum from {lit}`start` in the range.
Proof sketch: induction on {lit}`n`. Put first a row whose weight moves the sum toward zero: a
weight at most zero when the sum is at least zero, a positive weight when the sum is negative. The
new sum is between the old sum and that weight, so in the range. When no such row is left, each
later weight has the sign of the sum, so the running sums move in one direction to the total. -/
theorem exists_staysWithin (low high : Int) (weight : α → Int) (n : Nat) : ∀ (rows : List α),
    rows.length = n → (∀ a ∈ rows, low ≤ weight a ∧ weight a ≤ high) → ∀ start : Int,
    low ≤ start → start ≤ high → low ≤ start + (rows.map weight).sum →
    start + (rows.map weight).sum ≤ high →
    ∃ arranged : List α, arranged.Perm rows ∧ StaysWithin low high start (arranged.map weight) := by
  induction n with
  | zero =>
    intro rows length _ start lower upper _ _
    rw [List.eq_nil_of_length_eq_zero length]
    exact ⟨[], .nil, (staysWithin_nil ..).mpr ⟨lower, upper⟩⟩
  | succ n ih =>
    intro rows length inRange start lower upper totalLower totalUpper
    by_cases good : ∃ a ∈ rows, (0 ≤ start ∧ weight a ≤ 0) ∨ (start < 0 ∧ 0 < weight a)
    · obtain ⟨a, member, toward⟩ := good
      have bounds := inRange a member
      obtain ⟨before, after, rfl⟩ := List.append_of_mem member
      simp only [List.map_append, List.map_cons, List.sum_append, List.sum_cons]
        at totalLower totalUpper
      obtain ⟨arranged, p, stays⟩ := ih (before ++ after) (by simp at length ⊢; omega)
        (fun b m => inRange b (by rcases List.mem_append.mp m with m | m <;> simp [m]))
        (start + weight a) (by omega) (by omega)
        (by simp only [List.map_append, List.sum_append]; omega)
        (by simp only [List.map_append, List.sum_append]; omega)
      exact ⟨a :: arranged, (p.cons a).trans List.perm_middle.symm,
        (staysWithin_cons ..).mpr ⟨⟨lower, upper⟩, stays⟩⟩
    · match rows, length with
      | a :: rest, length =>
        have bounds := inRange a (List.mem_cons_self ..)
        have sign := fun b m => fun h => good ⟨b, List.mem_cons_of_mem a m, h⟩
        have head := fun h => good ⟨a, List.mem_cons_self .., h⟩
        have restSign := sum_map_sign weight rest
        simp only [List.map_cons, List.sum_cons] at totalLower totalUpper
        have restBound : (0 ≤ start → 0 ≤ (rest.map weight).sum) ∧
            (start < 0 → (rest.map weight).sum ≤ 0) :=
          ⟨fun h => restSign.1 fun b m => by have : ¬_ := sign b m; omega,
            fun h => restSign.2 fun b m => by have : ¬_ := sign b m; omega⟩
        obtain ⟨arranged, p, stays⟩ := ih rest (by simpa using length)
          (fun b m => inRange b (List.mem_cons_of_mem a m)) (start + weight a)
          (by have : ¬_ := head; omega) (by have : ¬_ := head; omega) (by omega) (by omega)
        exact ⟨a :: arranged, p.cons a, (staysWithin_cons ..).mpr ⟨⟨lower, upper⟩, stays⟩⟩

end Belay.Sqlite.Model
