module

import Belay.Sqlite.Model.Values.Scalar.InValueEqualsLaws
import all Belay.Sqlite.Model.Expressions.Arithmetic
import all Belay.Sqlite.Model.Expressions.Comparison
import all Belay.Sqlite.Model.Expressions.ExprEval
import all Belay.Sqlite.Model.Expressions.ExprFault
import all Belay.Sqlite.Model.Expressions.Functions
import all Belay.Sqlite.Model.Expressions.InValueLaws
import all Belay.Sqlite.Model.Expressions.Scalar
import all Belay.Sqlite.Model.Expressions.Truth
public import Belay.Sqlite.Model.Expressions.Arithmetic
public import Belay.Sqlite.Model.Expressions.Comparison
public import Belay.Sqlite.Model.Expressions.ExprEval
public import Belay.Sqlite.Model.Expressions.ExprFault
public import Belay.Sqlite.Model.Expressions.Functions
public import Belay.Sqlite.Model.Expressions.Scalar
public import Belay.Sqlite.Model.Expressions.Truth
public import Belay.Sqlite.Model.Forms.Exec
public import Belay.Sqlite.Model.Values.Exec

public section

set_option doc.verso true

/-! {lit}`x NOT IN (SELECT c FROM u)` against {lit}`NOT (x = c1 OR x = c2 OR ...)` (task
20261027, value law). {name}`Belay.Sqlite.Model.Resolved.inValue` takes the affinity and the collation of the
{lit}`IN` test, and a comparison {lit}`x = c` takes its own affinity and collation, so the two are separate
parameters here. This module has no fact about a table, a schema or a catalog. -/

namespace Belay.Sqlite.Model.Resolved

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

end Belay.Sqlite.Model.Resolved
