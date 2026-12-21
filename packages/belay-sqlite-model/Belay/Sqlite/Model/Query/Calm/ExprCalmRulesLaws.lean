module

import all Belay.Sqlite.Model.Query.Calm.ExprCalmLaws
import all Belay.Sqlite.Model.Query.Calm.StatementCalmLaws
public import Belay.Sqlite.Model.Query.Calm.StatementCalmLaws

public section

set_option doc.verso true

/-! When arguments and scalar calls are calm. -/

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
  have step (test : Expr → Bool) := Expr.any_step test (Expr.scalar function arguments)
  simp only [Expr.Calm, Arguments.Calm, step, Expr.isFallibleCall_step, Expr.readsClockHere_step, Expr.readsCounterHere_step,
    Bool.false_or, Bool.or_eq_false_iff]
  grind

end Belay.Sqlite.Model.Resolved
