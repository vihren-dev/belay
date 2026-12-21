module

public import Belay.Sqlite.Model.Expressions.EvalContextLaws
import all Belay.Sqlite.Model.Expressions.ExprFault
public import Belay.Sqlite.Model.Expressions.ExprFault

public section

set_option doc.verso true

/-! Parameter bindings for calm queries without subqueries. -/

namespace Belay.Sqlite.Model

/-- The context in which a calm statement without subqueries evaluates its expressions: the clock
value 0, no counter, and the values bound to its parameters. -/
abbrev Resolved.EvalContext.bound (parameters : List Value) : Resolved.EvalContext :=
  { Resolved.EvalContext.plain 0 with parameters }

/-- For every list of values, the values bound to the parameters of the context of the values are the values. Proof
sketch: the definition computes. -/
theorem Resolved.EvalContext.bound_parameters (parameters : List Value) :
    (Resolved.EvalContext.bound parameters).parameters = parameters := rfl

/-- For every list of parameters, the bound context gives a faultless run at every index
and outer row. Proof sketch: its subquery lookup returns the empty run by definition. -/
theorem Resolved.EvalContext.bound_quiet (parameters : List Value) : (Resolved.EvalContext.bound parameters).Quiet :=
  fun _ _ => rfl

/-- Bound parameters preserve the certainty of every empty run. Proof sketch: both flags reduce to true. -/
theorem Resolved.EvalContext.bound_certain (parameters : List Value) :
    (Resolved.EvalContext.bound parameters).Certain := fun _ _ => ⟨rfl, rfl⟩

/-- The context of bound values sets only the parameters of the plain context at
clock zero. Proof sketch: expand the parameter update. -/
theorem Resolved.EvalContext.bound_eq (parameters : List Value) :
    Resolved.EvalContext.bound parameters = { Resolved.EvalContext.plain 0 with parameters } := by rfl

/-- A zero-clock context with no counter observations and the supplied bindings is the bound context.
Proof sketch: both records have the default counter view. -/
theorem Resolved.EvalContext.plain_bound (parameters : List Value) :
    { Resolved.EvalContext.plain 0 with parameters, counters := {} } =
      Resolved.EvalContext.bound parameters := by rfl

/-- Bound values do not change subquery lookup. Proof sketch: each row gives the empty run. -/
theorem Resolved.EvalContext.bound_rowFree (parameters : List Value) :
    (Resolved.EvalContext.bound parameters).RowFree := by
  rw [← Resolved.EvalContext.plain_bound]
  exact (Resolved.EvalContext.plain_rowFree 0).withBindings _ _

end Belay.Sqlite.Model
