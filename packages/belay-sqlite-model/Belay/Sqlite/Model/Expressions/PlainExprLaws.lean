module

public import Belay.Sqlite.Model.Expressions.ExprEval
import all Belay.Sqlite.Model.Expressions.ExprEval
import all Belay.Sqlite.Model.Expressions.ExprFault
import Belay.Sqlite.Model.Expressions.ScalarLaws
import Belay.Sqlite.Model.Forms.ExprAnyLaws

import all Belay.Sqlite.Model.Expressions.ExprCongruenceLaws

public section

set_option doc.verso true

/-! A row without subquery faults or uncertain reads can evaluate expressions
that have no fallible calls without a fault. -/

namespace Belay.Sqlite.Model.Resolved

/-- For the given outer row, every subquery index gives a faultless run. -/
def EvalContext.QuietAt (context : EvalContext) (row : List Value) : Prop :=
  ∀ index, (context.subqueries index row).fault = .none

/-- For the given outer row, every subquery index gives a certain first value and a
certain multiset of first-column values, as in {name}`EvalContext.Certain`. -/
def EvalContext.CertainAt (context : EvalContext) (row : List Value) : Prop :=
  ∀ index, (context.subqueries index row).firstCertain = true ∧
    (context.subqueries index row).rowsCertain = true

/-- A quiet context is quiet at each row. Apply the premise to that row. -/
theorem EvalContext.Quiet.at {context : EvalContext} (quiet : context.Quiet) (row : List Value) :
    context.QuietAt row := fun index => quiet index row

/-- A certain context is certain at each row. Apply the premise to that row. -/
theorem EvalContext.Certain.at {context : EvalContext} (certain : context.Certain)
    (row : List Value) : context.CertainAt row := fun index => certain index row

/-- If the row satisfies {name}`EvalContext.QuietAt` and {name}`EvalContext.CertainAt`,
each expression without a fallible call at any depth evaluates without a fault on the row.
Proof sketch: induct on the expression and its arguments. The premises settle the subquery
reads. A scalar call that cannot fail gives a value by {name}`ScalarFunction.apply_ok`. -/
theorem Expr.fault_of_plain_at (context : EvalContext) (row : List Value)
    (quiet : context.QuietAt row) (certain : context.CertainAt row) (expression : Expr)
    (plain : expression.any Expr.isFallibleCall = false) :
    (expression.evaluate context row).2 = .none := by
  induction expression using Expr.rec
    (motive_2 := fun arguments => arguments.any Expr.isFallibleCall = false → (arguments.evaluate context row).2 = .none) <;>
    (first | rw [Expr.any_step] at plain | rename_i allowed; rw [Arguments.any_step] at allowed) <;>
    simp_all [Expr.isFallibleCall_step, Expr.evaluate, Arguments.evaluate, Fault.join, Fault.soften,
      EvalContext.QuietAt, EvalContext.CertainAt]
  case scalar function arguments ih =>
    have safe := plain.1
    have quiet := ih
    cases function
    case iif =>
      cases arguments with
      | nil => simp [Expr.evaluate]
      | cons head tail =>
        simp only [Arguments.evaluate] at quiet
        simp only [Expr.evaluate]
        rcases first : (head.evaluate context row).2 with _ | _ | _ <;>
          rcases later : (tail.evaluate context row).2 with _ | _ | _ <;>
          simp_all [Fault.join, Fault.soften]
    all_goals
      obtain ⟨value, ok⟩ := ScalarFunction.apply_ok _ (arguments.evaluate context row).1 safe
      simp [Expr.evaluate, ok, quiet, Fault.join, Fault.ofFunction]

/-- For every context satisfying {name}`EvalContext.Quiet` and {name}`EvalContext.Certain`, each
row and expression without a fallible call at any depth ({name}`Expr.isFallibleCall`, {name}`Expr.any`),
the fault of the expression over the row in the context is {lean}`Fault.none`. Proof sketch:
{name}`Expr.fault_of_plain_at`, for a context that is quiet at every row. -/
theorem Expr.fault_of_plain (context : EvalContext) (quiet : context.Quiet)
    (certain : context.Certain) (row : List Value) (expression : Expr)
    (plain : expression.any Expr.isFallibleCall = false) : (expression.evaluate context row).2 = .none :=
  Expr.fault_of_plain_at context row (quiet.at row) (certain.at row) expression plain

/-- On each row an expression with neither a fallible call nor a subquery has no fault.
Replace the unused subquery reader by a quiet reader and apply the plain-expression law. -/
theorem Expr.fault_without_subqueries (ctx : EvalContext) (row : List Value) (e : Expr)
    (plain : e.any Expr.isFallibleCall = false) (clean : e.any Expr.namesSubquery = false) :
    (e.evaluate ctx row).2 = .none := by
  let other := { ctx with subqueries := (EvalContext.plain ctx.clock).subqueries }
  have eq := Expr.evaluate_congr ctx other row row Expr.namesSubquery
    (fun node ok => by cases node <;> simp_all [Expr.namesSubquery_step, Expr.ReadsAgree, other])
    e clean
  rw [eq.1]
  exact e.fault_of_plain_at other row (fun _ => rfl) (fun _ => ⟨rfl, rfl⟩) plain

/-- At every row, quietness means that each lookup is faultless.
Proof sketch: unfold the predicate. -/
theorem EvalContext.quietAt_iff (ctx : EvalContext) (row : List Value) :
    ctx.QuietAt row ↔ ∀ i, (ctx.subqueries i row).fault = .none := by rfl

/-- At every row, certainty requires both flags for each lookup.
Proof sketch: unfold the predicate. -/
theorem EvalContext.certainAt_iff (ctx : EvalContext) (row : List Value) :
    ctx.CertainAt row ↔ ∀ i, (ctx.subqueries i row).firstCertain = true ∧
      (ctx.subqueries i row).rowsCertain = true := by rfl

/-- A context is quiet exactly when every subquery lookup on every row is faultless.
Proof sketch: unfold quietness. -/
theorem EvalContext.quiet_iff (ctx : EvalContext) :
    ctx.Quiet ↔ ∀ i row, (ctx.subqueries i row).fault = .none := by rfl

end Belay.Sqlite.Model.Resolved
