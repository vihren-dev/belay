module

public import Belay.Sqlite.Model.Catalog.Exec -- shake: keep (ADR 0036 D4)
public import Belay.Sqlite.Model.Expressions.ContextLaws
public import Belay.Sqlite.Model.Expressions.ExprEval
public import Belay.Sqlite.Model.Expressions.Operations
public import Belay.Sqlite.Model.Expressions.StructureLaws
public import Belay.Sqlite.Model.Forms.Exec
public import Belay.Sqlite.Model.Values.Exec
import Belay.Sqlite.Model.Catalog.StoredCellLaws
import Belay.Sqlite.Model.Expressions.EvaluationLaws
import Belay.Sqlite.Model.Values.Core.ValueLaws
import Belay.Sqlite.Model.Values.Scalar.FunctionLaws
import all Belay.Sqlite.Model.Expressions.ContextLaws
import all Belay.Sqlite.Model.Expressions.EvaluationLaws
import all Belay.Sqlite.Model.Expressions.ExprEval
import all Belay.Sqlite.Model.Expressions.Operations
import all Belay.Sqlite.Model.Expressions.StructureLaws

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

section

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

/-! Equality of integer keys under any collation. -/

/-- For every collation and two integers, the integers compare as equal under the collation
only when they are equal.
Proof sketch: a collation keeps an integer, and two integers of the same rank compare by their
scaled values, which are equal only for equal integers. -/
theorem Collation.compare_integer_eq (collation : Collation) (first second : Int)
    (equal : collation.compare (.integer first) (.integer second) = .eq) : first = second := by
  rw [Collation.compare_integer] at equal
  exact Int.compare_eq_eq.mp equal

end

/-! Storage classes and probes for equality lookups. -/

/-- For every collation and value, the collation key of the value has the same storage class
({name}`Value.rank`) as the value. Proof sketch: case analysis on the collation and the value. -/
theorem Collation.key_rank (collation : Collation) (value : Value) : (collation.key value).rank = value.rank := by
  cases collation <;> cases value <;> simp [Collation.key, Value.rank_text]

/-- For every collation and two values of different storage classes ({name}`Value.rank`), the comparison of the
values under the collation is not {lean}`Ordering.eq`. Proof sketch: the comparison starts with the ranks of the
keys ({name}`Collation.key_rank`), which differ. -/
theorem Collation.compare_ne_of_rank_ne (collation : Collation) {first second : Value}
    (different : first.rank ≠ second.rank) : collation.compare first second ≠ .eq := by
  apply Value.compare_ne_of_rank_ne
  rwa [Collation.key_rank, Collation.key_rank]

/-! Expressions that read only their row and the bound values (ADR 0017, S6). A condition such as
{lit}`customer_id = $c AND expires_at < $now` names columns, literals and parameters, and combines
them with comparisons and logic. Its value does not depend on the subqueries of the context, so a
subquery that runs in a context other than the statement's context still evaluates it in the same way.
The module proves this independence, that such an expression has no fault, and the
complement law of the guide's purge claim: a row for which the condition {lit}`IS NOT 1` is true is
not selected by the condition. -/

namespace Resolved

/-- The expressions that read only their row and the bound values: columns, literals, parameters,
comparisons, {lit}`AND`, {lit}`OR`, {lit}`NOT` and {lit}`IS NULL` of such expressions. For example
{lit}`customer_id = $c AND expires_at < $now` is one; an expression with {lit}`EXISTS`, a function call
or a clock read is not. -/
inductive Expr.Rowwise : Expr → Prop where
  /-- A column. -/
  | column (position : Nat) : Rowwise (.column position)
  /-- A literal. -/
  | literal (value : Value) : Rowwise (.literal value)
  /-- A parameter. -/
  | parameter (number : Nat) : Rowwise (.parameter number)
  /-- A comparison of two such expressions. -/
  | compare (operator : Comparison) (affinity : Option Affinity) {left right : Expr} (collation : Collation) :
      Rowwise left → Rowwise right → Rowwise (.compare operator affinity left right collation)
  /-- {lit}`AND` of two such expressions. -/
  | and {left right : Expr} : Rowwise left → Rowwise right → Rowwise (.and left right)
  /-- {lit}`OR` of two such expressions. -/
  | or {left right : Expr} : Rowwise left → Rowwise right → Rowwise (.or left right)
  /-- {lit}`NOT` of such an expression. -/
  | not {operand : Expr} : Rowwise operand → Rowwise (.not operand)
  /-- {lit}`IS NULL` or {lit}`IS NOT NULL` of such an expression. -/
  | isNull {operand : Expr} (negated : Bool) : Rowwise operand → Rowwise (.isNull operand negated)

/-- Every {name}`Expr.Rowwise` expression has no node that reads beyond the row and
parameters. Proof sketch: induction on the syntax certificate, without evaluator reasoning. -/
theorem Expr.Rowwise.localReads {expression : Expr} (rowwise : expression.Rowwise) :
    expression.any Expr.readsBeyondRowAndParameters = false := by
  induction rowwise <;> rw [Expr.any_step] <;> simp_all [Expr.readsBeyondRowAndParameters]

/-- For every row-wise expression, row and two contexts with equal parameter lists, the
value/fault pair is equal. Proof sketch: {name}`Expr.Rowwise.localReads` supplies the read
boundary to {name}`Expr.evaluate_rowAndParameters`; project the pair equality. -/
theorem Expr.Rowwise.evaluate_congr {expression : Expr} (rowwise : expression.Rowwise) (first second : EvalContext)
    (row : List Value) (same : first.parameters = second.parameters) :
    expression.evaluate first row = expression.evaluate second row :=
  (expression.evaluate_rowAndParameters rowwise.localReads first second row same).1

/-- For every row-wise expression and row, two contexts binding the same parameters
give the same value. Proof sketch: project the value from {name}`Expr.Rowwise.evaluate_congr`. -/
theorem Expr.Rowwise.eval_congr {expression : Expr} (rowwise : expression.Rowwise) (first second : EvalContext)
    (row : List Value) (same : first.parameters = second.parameters) :
    expression.eval first row = expression.eval second row := by
  simp only [Expr.eval, rowwise.evaluate_congr first second row same]

/-- For every row-wise expression, context and row, the evaluation has no fault. Proof sketch: induction over
the expression; no form of it can fail, and the join and the softening of no faults is no fault. -/
theorem Expr.Rowwise.fault_none {expression : Expr} (rowwise : expression.Rowwise) (context : EvalContext)
    (row : List Value) : (expression.evaluate context row).2 = .none := by
  induction rowwise with
  | column | literal | parameter => simp [Expr.evaluate]
  | compare _ _ _ _ _ left right => simp [Expr.evaluate, left, right, Fault.join]
  | and _ _ left right => simp [Expr.evaluate, left, right, Fault.join, Fault.soften]
  | or _ _ left right => simp [Expr.evaluate, left, right, Fault.join, Fault.soften]
  | not _ ih => simp [Expr.evaluate, ih]
  | isNull _ _ ih => simp [Expr.evaluate, ih]

/-- For every two values, {lit}`a AND b` is NULL, 0 or 1. Proof sketch: the definition of the value has three
results. -/
theorem Value.and_cases (a b : Value) :
    Value.and a b = .null ∨ Value.and a b = .integer 0 ∨ Value.and a b = .integer 1 := by
  unfold Value.and
  by_cases h : (falsy a || falsy b) = true
  · simp [h, truth]
  · by_cases n : (a.isNull || b.isNull) = true <;> simp [h, n, truth]

/-- For every value that is NULL, 0 or 1: if {lit}`value IS NOT 1` is true, the value is not true. In plain
words: a row that the condition {lit}`IS NOT 1` accepts is a row that the condition itself does not select, even
when the condition is NULL. Proof sketch: the three values, with the comparison of the integers 0 and 1. -/
theorem truthy_isNot_one_of_cases (value : Value)
    (cases : value = .null ∨ value = .integer 0 ∨ value = .integer 1) :
    truthy (Comparison.apply .isNot value (.integer 1)) = true → truthy value = false := by
  rcases cases with rfl | rfl | rfl <;>
    simp [Comparison.apply, truth, truthy, Value.isNull, Collation.compare_integer, Comparison.holds]

/-- For every two conditions, context and row: if {lit}`(left AND right) IS NOT 1` is true for the row, then
{lit}`left AND right` is not true for it. In plain words: a row that the NULL-aware condition accepts is a row that a
{lit}`DELETE` with the condition {lit}`left AND right` does not select, whatever the values of the parameters are
(NULL and text included). Proof sketch: {name}`Value.and_cases` and {name}`truthy_isNot_one_of_cases`. -/
theorem Expr.truthy_isNot_one_and (left right : Expr) (context : EvalContext) (row : List Value) :
    truthy ((Expr.compare .isNot none (.and left right) (.literal (.integer 1))).eval context row) = true →
      truthy ((Expr.and left right).eval context row) = false := by
  simp only [Expr.eval, Expr.evaluate, comparisonOperands]
  exact truthy_isNot_one_of_cases _ (Value.and_cases _ _)

/-- The value that a stored cell is compared with in {lit}`c = v`, for a comparison with the affinity of the column
({name}`comparisonOperands`): with INTEGER, REAL or NUMERIC affinity the value after
{name}`numericOperand`; with TEXT affinity the value after {name}`Value.store` of TEXT; with BLOB affinity or none the
value itself. -/
def comparisonProbe : Option Affinity → Value → Value
  | some .integer, value | some .real, value | some .numeric, value => numericOperand value
  | some .text, value => Value.store .text value
  | some .blob, value | none, value => value

/-- For every cell and affinity of INTEGER, REAL or NUMERIC: if the cell is in the form that a column of the affinity
stores ({name}`LiteralData.storedForm`), {name}`numericOperand` leaves it as it is. Proof sketch: only TEXT can change;
the store of a TEXT is its {name}`numericText`, or for REAL the read of that, which leaves a TEXT only when the
{name}`numericText` is the same TEXT. -/
theorem numericOperand_of_stored {affinity : Affinity} {cell : Value} (numeric : affinity ≠ .text ∧ affinity ≠ .blob)
    (stored : LiteralData.storedForm affinity cell = true) : numericOperand cell = cell := by
  have kept := (LiteralData.storedForm_iff _ _).mp stored
  cases cell with
  | text bytes =>
    exact numericText_of_stored_text numeric (kept.resolve_right (by simp))
  | null | integer _ | real _ | blob _ => rfl

/-! When SQL equality succeeds for two cells. -/

/-- For every two values and collation: the comparison {lit}`=` of the two values ({name}`Comparison.apply`) is true
({name}`truthy`) exactly when neither value is NULL and the two values compare as equal under the collation. Proof
sketch: unfold {name}`Comparison.apply` and split on NULL. -/
theorem truthy_eq_apply (left right : Value) (collation : Collation) :
    truthy (Comparison.eq.apply left right collation) = true ↔
      left ≠ .null ∧ right ≠ .null ∧ collation.compare left right = .eq := by
  cases left <;> cases right <;> simp [Comparison.apply, Value.isNull, truth, truthy, Comparison.holds]

/-- For every affinity of the comparison, collation, stored cell and value: if the comparison {lit}`cell = value` is
true after the affinity is applied ({name}`comparisonOperands`), the cell is not NULL and compares as equal, under the
collation, to the probe ({name}`comparisonProbe`) of the value. The cell must be in the stored form of the column's
affinity ({name}`LiteralData.storedForm`) when the comparison has an affinity. Proof sketch: for BLOB affinity
and none, the operands are the cell and the value; for INTEGER, REAL and NUMERIC the cell stays
({name}`numericOperand_of_stored`); for TEXT, a TEXT cell meets the TEXT of the value, a BLOB cell meets a BLOB or a TEXT
unchanged, and a BLOB cell never equals a number (different storage classes,
{name}`Collation.compare_ne_of_rank_ne`). -/
theorem cell_eq_probe {affinity : Option Affinity} {collation : Collation} {cell value : Value}
    (stored : ∀ column, affinity = some column → LiteralData.storedForm column cell = true)
    (accepted : truthy (Comparison.eq.apply (comparisonOperands affinity cell value).1
      (comparisonOperands affinity cell value).2 collation) = true) :
    cell ≠ .null ∧ collation.compare cell (comparisonProbe affinity value) = .eq := by
  rw [truthy_eq_apply] at accepted
  match affinity with
  | none | some .blob => exact ⟨accepted.1, accepted.2.2⟩
  | some .integer =>
    simp only [comparisonOperands, numericOperand_of_stored (affinity := .integer) (by decide) (stored _ rfl)] at accepted
    exact ⟨accepted.1, accepted.2.2⟩
  | some .real =>
    simp only [comparisonOperands, numericOperand_of_stored (affinity := .real) (by decide) (stored _ rfl)] at accepted
    exact ⟨accepted.1, accepted.2.2⟩
  | some .numeric =>
    simp only [comparisonOperands, numericOperand_of_stored (affinity := .numeric) (by decide) (stored _ rfl)] at accepted
    exact ⟨accepted.1, accepted.2.2⟩
  | some .text =>
    have cellStored : Value.store .text cell = cell :=
      ((LiteralData.storedForm_iff _ _).mp (stored .text rfl)).normalized (by decide)
    cases cell with
    | null =>
      refine absurd ?_ accepted.1
      simp only [comparisonOperands]
      split <;> simp [cellStored]
    | integer number => exact absurd cellStored (Value.store_text_integer_ne _)
    | real bits => exact absurd cellStored (Value.store_text_real_ne _)
    | text bytes =>
      simp only [comparisonOperands, Value.isText, Bool.true_or, ite_true, cellStored] at accepted
      exact ⟨accepted.1, accepted.2.2⟩
    | blob bytes =>
      cases value with
      | null =>
        refine absurd ?_ accepted.2.1
        simp only [comparisonOperands]
        split <;> simp [Value.store_null]
      | integer number =>
        simp only [comparisonOperands, Value.isText, Bool.or_false, Bool.false_eq_true, ite_false] at accepted
        exact absurd accepted.2.2 (Collation.compare_ne_of_rank_ne collation (Value.rank_blob_ne_integer _ _))
      | real bits =>
        simp only [comparisonOperands, Value.isText, Bool.or_false, Bool.false_eq_true, ite_false] at accepted
        refine absurd accepted.2.2 (Collation.compare_ne_of_rank_ne collation ?_)
        exact Value.rank_blob_ne_real _ _
      | text other =>
        simp only [comparisonOperands, Value.isText, Bool.or_true, ite_true, cellStored] at accepted
        exact ⟨accepted.1, accepted.2.2⟩
      | blob other =>
        simp only [comparisonProbe, Value.store_text_blob]
        simp only [comparisonOperands, Value.isText, Bool.or_false, Bool.false_eq_true, ite_false] at accepted
        exact ⟨accepted.1, accepted.2.2⟩

/-! A count at most one as a SQL comparison. -/

/-- The result of a subquery that gives one row with the integer {lit}`count`, no fault and certain rows, as
{lit}`SELECT count(*) FROM t` does. -/
def SubqueryRun.count (count : Nat) : Resolved.SubqueryRun :=
  { rows := [[.integer count]], fault := .none }

/-- For every parameters and number of rows: the condition {lit}`n <= 1`, with the subquery value {lit}`n`
({name}`Resolved.SubqueryRun.count`) in the context of the parameters, with no affinity, under the binary collation,
against the integer literal 1, is true ({name}`truthy`) exactly when the number
is at most one. Proof sketch: the comparison of two integers under any collation is the order of the integers
({name}`Collation.compare_integer`). -/
theorem truthy_count_le_one (parameters : List Value) (n : Nat) :
    truthy ((Expr.compare .le none (.subquery 0) (.literal (.integer 1)) .binary).eval
      ((EvalContext.bound parameters).withRuns [SubqueryRun.count n]) []) = decide (n ≤ 1) := by
  simp [Expr.eval_compare, Expr.eval_subquery, Expr.eval_literal, EvalContext.withRuns_subqueries, comparisonOperands,
    SubqueryRun.count, Value.isNull, Comparison.holds, Collation.compare_integer, truth, truthy, Comparison.apply]
  rcases Int.lt_trichotomy (n : Int) 1 with less | equal | greater
  · simp [Int.compare_eq_lt.2 less, show n ≤ 1 by omega]
  · simp [equal, show n ≤ 1 by omega]
  · simp [Int.compare_eq_gt.2 greater, show ¬ n ≤ 1 by omega]

end Resolved

end Belay.Sqlite.Model
