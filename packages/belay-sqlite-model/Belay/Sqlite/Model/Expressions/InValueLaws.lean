module

public import Belay.Sqlite.Model.Expressions.ExprEval
public import Belay.Sqlite.Model.Expressions.Operations
public import Belay.Sqlite.Model.Forms.Exec
public import Belay.Sqlite.Model.Values.Exec
import Belay.Sqlite.Model.Expressions.EvaluationLaws
import Belay.Sqlite.Model.Values.Scalar.FunctionLaws
import all Belay.Sqlite.Model.Expressions.EvaluationLaws
import all Belay.Sqlite.Model.Expressions.ExprEval
import all Belay.Sqlite.Model.Expressions.Operations

public section

set_option doc.verso true

/-! When {lit}`x IN (q)` is true (ADR 0017, S4): {name}`Belay.Sqlite.Model.Resolved.inValue` in logic. The test
is true exactly when {lit}`x` is not NULL and some value of the subquery is not NULL and compares equal to
{lit}`x` under the affinity and the collation. {lit}`x NOT IN (q)` is true for an empty subquery, and else
exactly when {lit}`x` is not NULL, no value compares equal, and no value is NULL. -/

namespace Belay.Sqlite.Model.Resolved

/-- For every affinity, collation, value and candidates, {lit}`x IN (q)` is true exactly when {lit}`x` is not NULL and some
candidate is not NULL and compares equal to {lit}`x` after the affinity is applied
({name}`comparisonOperands`) under the collation. An empty list of candidates gives no candidate, so the test is
not true; a NULL value gives NULL, which is not true. Proof sketch: unfold {name}`inValue`; the four cases of its
definition give an empty list (zero), a NULL value (NULL), a match (one), and the others (NULL or zero), of which only
the match is true. -/
theorem truthy_inValue_eq_true (affinity : Option Affinity) (collation : Collation) (value : Value)
    (candidates : List Value) :
    truthy (inValue affinity collation false value candidates) = true ↔
      value.isNull = false ∧ ∃ candidate ∈ candidates,
        (!(comparisonOperands affinity value candidate).2.isNull &&
          collation.compare (comparisonOperands affinity value candidate).1
            (comparisonOperands affinity value candidate).2 == .eq) = true := by
  have null : truthy .null = false := rfl
  unfold inValue
  split
  · next empty =>
    have none : candidates = [] := List.isEmpty_iff.mp empty
    simp [none, truthy_truth]
  · next empty =>
    split
    · next isNull => simp [null, isNull]
    · next isNull =>
      split
      · next found => simp_all [List.any_eq_true]
      · next found =>
        split
        · next nulls => simp_all [List.any_eq_true]
        · next nulls => simp_all [truthy_truth, List.any_eq_true]

/-! {lit}`x NOT IN (SELECT c FROM u)` against {lit}`NOT (x = c1 OR x = c2 OR ...)` (task
20261027, value law). {name}`Belay.Sqlite.Model.Resolved.inValue` takes the affinity and the collation of the
{lit}`IN` test, and a comparison {lit}`x = c` takes its own affinity and collation, so the two are separate
parameters here. This module has no fact about a table, a schema or a catalog. -/


/-- Whether a candidate matches the probe in an {lit}`IN` test: the candidate is not NULL and compares equal
to the probe after the affinity is applied ({name}`comparisonOperands`) under the collation. This is the
test that {name}`inValue` makes for each candidate. -/
def inMatches (affinity : Option Affinity) (collation : Collation) (value candidate : Value) : Bool :=
  let (a, b) := comparisonOperands affinity value candidate
  !b.isNull && collation.compare a b == .eq

/-- The value of the comparison {lit}`left op right` for any comparison operator with an affinity and a collation, as
{name}`Expr.evaluate` computes it for {lit}`Expr.compare`: the operands go through {name}`comparisonOperands`, and then
{name}`Comparison.apply` compares them. -/
def compareValue (operator : Comparison) (affinity : Option Affinity) (collation : Collation)
    (left right : Value) : Value :=
  let (a, b) := comparisonOperands affinity left right
  operator.apply a b collation

/-- The value of the comparison {lit}`left = right`: {name}`compareValue` for the operator {lit}`=`. -/
def equalsValue (affinity : Option Affinity) (collation : Collation) (left right : Value) : Value :=
  compareValue .eq affinity collation left right

/-- For every context, row, affinity and collation, evaluating an equality gives
{name}`equalsValue` of the evaluated operands. Proof sketch: compute the value component
of the comparison without inspecting the faults. -/
theorem Expr.eval_equalsValue (context : EvalContext) (row : List Value) (affinity : Option Affinity)
    (left right : Expr) (collation : Collation) :
    (Expr.compare .eq affinity left right collation).eval context row =
      equalsValue affinity collation (left.eval context row) (right.eval context row) := by rfl

/-- The value of {lit}`x = c1 OR x = c2 OR ...` over the candidates, with the affinity and the collation of
the comparison {lit}`=`. The disjunction of no comparison is 0. -/
def equalsAny (affinity : Option Affinity) (collation : Collation) (value : Value) (candidates : List Value) : Value :=
  candidates.foldr (fun candidate rest => (equalsValue affinity collation value candidate).or rest) (truth false)

/-- For every value, {name}`numericOperand` gives NULL exactly for NULL. Proof sketch: only a text changes,
and {name}`numericText_isNull` covers it. -/
theorem numericOperand_isNull (value : Value) : (numericOperand value).isNull = value.isNull := by
  cases value
  case text bytes => exact numericText_isNull bytes
  all_goals rfl

/-- For every affinity and operands, {name}`comparisonOperands` keeps the NULL state of both operands: the
left result is NULL exactly when the left operand is, and the same for the right. Proof sketch: each
branch of the definition applies {name}`numericOperand` or {name}`Value.store`, which keep NULL
({name}`numericOperand_isNull`, {name}`store_isNull`). -/
theorem comparisonOperands_isNull (affinity : Option Affinity) (left right : Value) :
    (comparisonOperands affinity left right).1.isNull = left.isNull ∧
      (comparisonOperands affinity left right).2.isNull = right.isNull := by
  rcases affinity with _ | affinity
  · exact ⟨rfl, rfl⟩
  · cases affinity <;> simp only [comparisonOperands, numericOperand_isNull, and_self] <;> try exact ⟨rfl, rfl⟩
    all_goals split <;> simp only [store_isNull, and_self]

/-- For every two operands, a comparison without affinity keeps them ({name}`comparisonOperands`). Proof sketch: the case
without affinity of the definition computes. -/
theorem comparisonOperands_none (left right : Value) : comparisonOperands none left right = (left, right) := by rfl

/-- For every affinity, collation, probe and candidates, {name}`inValue` is its four cases: the value of an empty
list (1 when negated), NULL for a NULL probe, the value of a match, and NULL for a NULL candidate, else the
value of no match. Proof sketch: the right side is the definition of {name}`inValue`, with the test of a
candidate named {name}`inMatches`. -/
theorem inValue_cases (affinity : Option Affinity) (collation : Collation) (negated : Bool) (value : Value)
    (candidates : List Value) :
    inValue affinity collation negated value candidates =
      if candidates.isEmpty then truth negated
      else if value.isNull then .null
      else if candidates.any (inMatches affinity collation value) then truth (!negated)
      else if candidates.any (·.isNull) then .null
      else truth negated := by rfl

/-- For two tests that agree on every element of a list, the list has an element that passes the first
exactly when it has one that passes the second. Proof sketch: induction on the list. -/
theorem any_congr_of_mem {α : Type} {elements : List α} {first second : α → Bool}
    (agree : ∀ element ∈ elements, first element = second element) : elements.any first = elements.any second := by
  induction elements with
  | nil => rfl
  | cons element rest ih =>
    simp only [List.any_cons, agree element (by simp),
      ih (fun other member => agree other (by simp [member]))]

/-- For every pair of values, BLOB comparison affinity keeps both operands.
Proof sketch: unfold the BLOB case. -/
theorem comparisonOperands_blob (left right : Value) :
    comparisonOperands (some .blob) left right = (left, right) := by rfl

/-! The truth rules of a comparison in a {lit}`WHERE` condition (ADR 0027 D1, expression phase):
the affinity of a comparison ({name}`Belay.Sqlite.Model.Resolved.comparisonOperands`) converts no
value to NULL and no NULL to a value, so {lit}`x IS NOT NULL` is true exactly when {lit}`x` is not
NULL under every affinity and collation, and an ordinary comparison that is true has two operands
that are not NULL and whose converted values satisfy the operator. These are the facts that a
filter gives to the rows that it keeps. -/


/-- For every pair of values and every collation, {lit}`IS NOT` accepts exactly the pairs that
{lit}`IS` rejects. For example, {lit}`NULL IS NOT 7` is true. Use {lean}`Collation.binary`
for the default collation. Proof sketch: split on whether each value is NULL and on their
ordering under the collation. -/
theorem truthy_isNot (left right : Value) (collation : Collation) :
    truthy (Comparison.isNot.apply left right collation) = !truthy (Comparison.is.apply left right collation) := by
  cases hl : left.isNull <;> cases hr : right.isNull <;> cases hc : collation.compare left right <;>
    simp [Comparison.apply, Comparison.holds, hl, hr, hc, truth, truthy]

/-- {lit}`x IS NOT NULL`: for every affinity, collation and value, the comparison {lit}`IS NOT`
of the value with NULL is true exactly when the value is not NULL. Proof sketch: the affinity
keeps both operands NULL or not ({name}`comparisonOperands_isNull`), and {lit}`IS NOT` with a
NULL operand tests the other. -/
theorem truthy_isNot_null (affinity : Option Affinity) (collation : Collation) (value : Value) :
    truthy (Comparison.isNot.apply (comparisonOperands affinity value .null).1
      (comparisonOperands affinity value .null).2 collation) = !value.isNull := by
  obtain ⟨first, second⟩ := comparisonOperands_isNull affinity value .null
  have null : (comparisonOperands affinity value .null).2.isNull = true := by rw [second]; rfl
  simp only [Comparison.apply, null, Bool.or_true, ite_true, first]
  cases value.isNull <;> rfl

/-- An ordinary comparison that is true: for every operator other than {lit}`IS` and
{lit}`IS NOT`, affinity, collation and two values, when the comparison of the converted values
({name}`comparisonOperands`) is true, then neither value is NULL and the converted values satisfy
the operator under the collation ({name}`Comparison.holds`). Proof sketch:
{name}`truthy_apply_ordinary` with {name}`comparisonOperands_isNull`. -/
theorem ordinary_of_truthy {operator : Comparison} (notIs : operator ≠ .is) (notIsNot : operator ≠ .isNot)
    {affinity : Option Affinity} {collation : Collation} {left right : Value}
    (holds : truthy (operator.apply (comparisonOperands affinity left right).1
      (comparisonOperands affinity left right).2 collation) = true) :
    left.isNull = false ∧ right.isNull = false ∧
      operator.holds (collation.compare (comparisonOperands affinity left right).1
        (comparisonOperands affinity left right).2) = true := by
  rw [truthy_apply_ordinary operator notIs notIsNot] at holds
  obtain ⟨first, second⟩ := comparisonOperands_isNull affinity left right
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at holds
  exact ⟨first ▸ holds.1.1, second ▸ holds.1.2, holds.2⟩

end Belay.Sqlite.Model.Resolved
