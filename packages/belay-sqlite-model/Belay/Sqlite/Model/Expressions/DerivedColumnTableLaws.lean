module

public import Belay.Sqlite.Model.Expressions.ExprEval
import all Belay.Sqlite.Model.Expressions.Arithmetic
import all Belay.Sqlite.Model.Expressions.Comparison
import all Belay.Sqlite.Model.Expressions.ExprEval
import all Belay.Sqlite.Model.Expressions.ExprFault
import all Belay.Sqlite.Model.Expressions.Functions
import all Belay.Sqlite.Model.Expressions.Scalar
import all Belay.Sqlite.Model.Expressions.Truth
public import Belay.Sqlite.Model.Forms.Exec -- shake: keep
public import Belay.Sqlite.Model.Values.Exec

public section

set_option doc.verso true

/-! Expressions whose values depend only on row cells. -/

namespace Belay.Sqlite.Model
open Resolved

/-- Whether the value of an expression does not depend on the context in which it is evaluated: the clock,
the parameters, the counters and the subqueries. For example, {lit}`lower(a)` is context-free, and
{lit}`a + ?1` is not. A stored expression must be context-free, because the backfill evaluates it in the
context of one statement and a lookup evaluates it in the context of another. -/
def Resolved.Expr.ContextFree (expression : Resolved.Expr) : Prop :=
  ∀ (first second : EvalContext) (cells : List Value), expression.eval first cells = expression.eval second cells

/-- Evaluation of a context-free expression is invariant at fixed cells.
Proof sketch: specialize the defining universal property. -/
theorem Resolved.Expr.ContextFree.eval_eq {expression : Resolved.Expr} (free : expression.ContextFree)
    (first second : Resolved.EvalContext) (cells : List Value) :
    expression.eval first cells = expression.eval second cells := free first second cells

end Belay.Sqlite.Model
