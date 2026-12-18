import Belay.Sqlite.Model.Query.Calm.StatementCalmLaws
import Belay.Sqlite.Model.Queries.Evaluation.ExprCalmLaws

set_option doc.verso true

namespace Belay.Sqlite.Model.Resolved

/-- Calm arguments of a call: no argument has a fallible call, a clock read or a counter call
in any of its parts, as {name}`Expr.Calm` says of an expression. -/
def Arguments.Calm (arguments : Arguments) : Prop :=
  arguments.any Expr.isFallibleCall = false ∧ arguments.any Expr.readsClockHere = false ∧
    ∀ kind, arguments.any (Expr.readsCounterHere kind) = false

/-- A call of a scalar function is calm exactly when the function cannot fail
({name}`ScalarFunction.canFail`) and its arguments are calm. {lit}`iif`, and so {lit}`CASE`, cannot
fail. Proof sketch: the call is a fallible call exactly when the function can fail, and it is no
clock read or counter call. -/
theorem Expr.calm_scalar (function : ScalarFunction) (arguments : Arguments) :
    (Expr.scalar function arguments).Calm ↔ function.canFail = false ∧ arguments.Calm := by
  simp only [Expr.Calm, Arguments.Calm, Expr.any, Expr.isFallibleCall, Expr.readsClockHere, Expr.readsCounterHere,
    Bool.false_or, Bool.or_eq_false_iff]
  grind

end Belay.Sqlite.Model.Resolved
