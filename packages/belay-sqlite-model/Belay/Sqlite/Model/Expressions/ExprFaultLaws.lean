module

public import Belay.Sqlite.Model.Expressions.ExprEval
public import Belay.Sqlite.Model.Expressions.ExprFault
import all Belay.Sqlite.Model.Expressions.ExprEvalLaws
import all Belay.Sqlite.Model.Expressions.ExprFault

public section

set_option doc.verso true

/-! The plain evaluation context supplies a quiet subquery callback. -/

namespace Belay.Sqlite.Model.Resolved

/-- Every plain context is quiet. Its empty run has no fault by definition. -/
theorem EvalContext.plain_quiet (clock : Int) : (EvalContext.plain clock).Quiet :=
  fun _ _ => rfl

/-- For every clock, {name}`EvalContext.plain` starts with no aggregate slots.
Proof sketch: the constructor uses the empty default. -/
theorem EvalContext.plain_aggregates (clock : Int) :
    (EvalContext.plain clock).aggregates = [] := by rfl

/-- At every clock, index and outer row, the plain context supplies a faultless empty run.
Proof sketch: apply its constant callback. -/
theorem EvalContext.plain_subqueries (clock : Int) (index : Nat) (row : List Value) :
    (EvalContext.plain clock).subqueries index row = { rows := [], fault := .none } := by rfl

/-- A NOT EXISTS expression evaluates to 1 without a fault when its subquery has no rows and no
fault. Proof sketch: evaluate EXISTS from the empty rows, then negate its value. -/
theorem Expr.evaluate_not_exists_empty (context : EvalContext) (row : List Value) (index : Nat)
    (rows : (context.subqueries index row).rows = [])
    (fault : (context.subqueries index row).fault = .none) :
    (Expr.not (.exists index)).evaluate context row = (.integer 1, .none) := by
  apply Prod.ext
  · rw [Expr.evaluate_fst, Expr.eval_not, Expr.eval_exists, rows]
    rw [not_truth]; rfl
  · rw [Expr.fault_not, Expr.fault_exists, fault]

/-- A context is certain exactly when every index and outer row give both a certain first
result and certain rows. Proof sketch: unfold the two requirements. -/
theorem EvalContext.certain_iff (ctx : EvalContext) :
    ctx.Certain ↔ ∀ index row, (ctx.subqueries index row).firstCertain = true ∧
      (ctx.subqueries index row).rowsCertain = true := by rfl

/-- For every fault, joining it after a faultless computation leaves it unchanged.
Proof sketch: the first clause of {name}`Fault.join` returns the second argument. -/
theorem Fault.none_join (other : Fault) : Fault.none.join other = other := by rfl

/-- Joining a possible fault to any fault other than a certain failure cannot
produce a certain failure. Proof sketch: inspect the three possible input faults. -/
theorem Fault.join_may_ne_must {fault : Fault} (clean : fault ≠ .must) :
    fault.join .may ≠ .must := by
  cases fault <;> simp_all [Fault.join]

/-- A plain context starts with the supplied clock and empty subquery results.
Proof sketch: expand the plain context and its default fields. -/
theorem EvalContext.plain_eq (clock : Int) :
    EvalContext.plain clock = { clock, subqueries := fun _ _ => { rows := [], fault := .none } } := by rfl

/-- Softening a faultless result leaves it faultless. Proof sketch: use the
faultless case of {name}`Fault.soften`. -/
theorem Fault.soften_none : Fault.none.soften = .none := by rfl

/-- The integer one passes a WHERE filter. Proof sketch: compute its truth value. -/
theorem truthy_one : truthy (.integer 1) = true := by rfl

end Belay.Sqlite.Model.Resolved
