module

import Belay.Sqlite.Model.Expressions.ComparisonLaws
import Belay.Sqlite.Model.Expressions.ExprEvalLaws
import Belay.Sqlite.Model.Values.Scalar.StoreValueLaws
import all Belay.Sqlite.Model.Expressions.Arithmetic
import all Belay.Sqlite.Model.Expressions.Comparison
import all Belay.Sqlite.Model.Expressions.ExprFault
public import Belay.Sqlite.Model.Expressions.BoundContextLaws
public import Belay.Sqlite.Model.Expressions.ExprEval
public import Belay.Sqlite.Model.Catalog.Exec -- shake: keep

public section

set_option doc.verso true

/-! Conditions comparing a column with a bound parameter under its affinity and collation. -/

namespace Belay.Sqlite.Model

/-- For every list of bindings and parameter number, convert the value at the
one-based position, defaulting to NULL. Proof sketch: unfold parameter lookup. -/
theorem parameterValue_eq (parameters : List Value) (number : Nat) :
    parameterValue parameters number = boundValue (parameters.getD (number - 1) .null) := by rfl

/-- The resolved condition {lit}`c = ?n` of a column: the column at a position compared with
parameter {lit}`n` under the affinity and the collation of the column. -/
def equalsParameter (cell : CatalogColumn) (position index : Nat) : Resolved.Expr :=
  .compare .eq (some cell.affinity) (.column position) (.parameter index) cell.collation

/-- For every column, position, parameter number, parameters and row: the condition
{name}`equalsParameter` is true when the cell of the row and the bound parameter are one value
that is not NULL, and the affinity leaves the value as it is. Proof sketch: unfold the comparison;
equal values are equal under every collation ({lit}`Collation.compare_eq_of_binary`). -/
theorem equalsParameter_true (cell : CatalogColumn) (position index : Nat) (parameters row : List Value)
    (stored : Value) (cellIs : row[position]?.getD .null = stored)
    (bound : boundValue (parameters[index - 1]?.getD .null) = stored) (notNull : stored.isNull = false)
    (same : Resolved.comparisonOperands (some cell.affinity) stored stored = (stored, stored)) :
    Resolved.truthy ((equalsParameter cell position index).eval (Resolved.EvalContext.bound parameters) row) =
      true := by
  simp [equalsParameter, Resolved.Expr.eval_compare, Resolved.Expr.eval_column,
    Resolved.Expr.eval_parameter, parameterValue, cellIs, bound, same]
  simp [Resolved.truthy_apply_ordinary, notNull, Comparison.holds, Collation.compare_eq_of_binary (Std.ReflCmp.compare_self (cmp := Value.compare))]

/-- For every column with INTEGER affinity and every integer, the affinity leaves a comparison of
the integer with itself as it is. Proof sketch: an integer is not text, so it stays a number. -/
theorem comparisonOperands_integer (cell : CatalogColumn) (value : Int) (integer : cell.affinity = .integer) :
    Resolved.comparisonOperands (some cell.affinity) (.integer value) (.integer value) =
      (.integer value, .integer value) := by
  simp [integer, Resolved.comparisonOperands, Resolved.numericOperand]

/-- For every column with TEXT affinity and every text, the affinity leaves a comparison of the text
with itself as it is. Proof sketch: a text stays text under TEXT affinity. -/
theorem comparisonOperands_text (cell : CatalogColumn) (value : List UInt8) (text : cell.affinity = .text) :
    Resolved.comparisonOperands (some cell.affinity) (.text value) (.text value) =
      (.text value, .text value) := by
  simp [text, Resolved.comparisonOperands, Value.isText, Value.store_text_text]

end Belay.Sqlite.Model
