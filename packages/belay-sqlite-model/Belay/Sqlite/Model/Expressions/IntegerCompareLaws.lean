module

import Belay.Sqlite.Model.Expressions.TruthLaws
import Belay.Sqlite.Model.Values.Core.ComparisonLaws
import all Belay.Sqlite.Model.Expressions.Comparison
import all Belay.Sqlite.Model.Expressions.ExprFault
import all Belay.Sqlite.Model.Expressions.Truth
public import Belay.Sqlite.Model.Expressions.Comparison
public import Belay.Sqlite.Model.Expressions.ExprFault
public import Belay.Sqlite.Model.Expressions.Truth

public section

set_option doc.verso true

/-! The comparison of two integers (ADR 0017, S4): under every collation it is the order of the integers, so
a comparison of two integers is the comparison of Lean's integers. The module also classifies values
for which a direct NOT BETWEEN test with integer bounds does not return true. -/

namespace Belay.Sqlite.Model

/-- For every collation and two integers, the comparison of the integers under the collation is the order of the
integers. Proof sketch: a collation keeps an integer, and two integers of the same rank compare by their scaled
values, which are the integers times the same positive number ({name}`Value.compare_integer`). -/
theorem Collation.compare_integer (collation : Collation) (first second : Int) :
    collation.compare (.integer first) (.integer second) = Ord.compare first second := by
  have key : ∀ value : Int, collation.key (.integer value) = .integer value := by
    intro value
    cases collation <;> rfl
  simp only [Collation.compare, key, Value.compare_integer]

/-- For every two integers, their order is greater, as a Boolean test, exactly when the second is less
than the first. Proof sketch: a Boolean equation is an equivalence of the two tests, and
{name}`Int.compare_eq_gt` gives it. -/
theorem Int.compare_beq_gt (first second : Int) : (compare first second == Ordering.gt) = decide (second < first) := by
  rw [Bool.eq_iff_iff]
  simp [Int.compare_eq_gt]

/-- For every two natural numbers, the integer literal of the first is less than the integer of the
second exactly when the first is less than the second. Lean writes a numeral such as {lit}`(1 : Int)` as
a literal, not as the integer of a natural number, so the law of the integers of two natural numbers
does not rewrite it. Proof sketch: the literal is by definition the integer of the natural number,
and {lit}`omega` decides the equivalence of the two orders. -/
theorem Int.ofNat_literal_lt_natCast (literal number : Nat) :
    ((no_index (OfNat.ofNat literal) : Int) < (number : Int)) ↔ literal < number := by
  change ((literal : Int) < number) ↔ literal < number
  omega

open Resolved

/-- For every value, pair of integer bounds and collation, if NOT BETWEEN is not true
when comparing the value directly with those bounds, the value is NULL, an integer
between the bounds, or a REAL. This sufficient classification places no bound on the
REAL case. Proof sketch: TEXT and BLOB rank above integers and fail the upper bound;
an integer's two comparisons give its lower and upper bounds; NULL and REAL give the
other two cases. -/
theorem Value.numeric_of_not_between (cell : Value) (low high : Int) (collation : Collation)
    (kept : truthy ((Comparison.ge.apply cell (.integer low) collation).and
      (Comparison.le.apply cell (.integer high) collation)).not = false) :
    cell = .null ∨ (∃ n, cell = .integer n ∧ low ≤ n ∧ n ≤ high) ∨ ∃ r, cell = .real r := by
  cases cell with
  | null => exact .inl rfl
  | real r => exact .inr (.inr ⟨r, rfl⟩)
  | integer n =>
    simp only [Comparison.apply, Value.isNull, Bool.false_or, Bool.false_eq_true, ite_false,
      Collation.compare_integer, Comparison.holds] at kept
    have lower : low ≤ n := by
      apply Classical.byContradiction
      intro bad
      have lt : n < low := by omega
      simp [Int.compare_eq_lt.mpr lt, Value.and, Value.not, falsy] at kept
    have upper : n ≤ high := by
      apply Classical.byContradiction
      intro bad
      have gt : high < n := by omega
      simp [Int.compare_eq_gt.mpr gt, Value.and, Value.not, falsy] at kept
    exact .inr (.inl ⟨n, rfl, lower, upper⟩)
  | text bytes | blob bytes =>
    cases collation <;>
      simp only [Comparison.apply, Collation.compare, Collation.key, Value.compare_text_integer,
        Value.compare_blob_integer] at kept <;> change true = false at kept <;> contradiction

end Belay.Sqlite.Model
