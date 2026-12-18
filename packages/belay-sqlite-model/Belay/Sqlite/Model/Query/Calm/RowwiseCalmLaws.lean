module

import Belay.Sqlite.Model.Forms.ExprAnyLaws
import Belay.Sqlite.Model.Forms.TraversalLaws
import Belay.Sqlite.Model.Query.Calm.ExprCalmLaws
import all Belay.Sqlite.Model.Query.Calm.StatementCalmLaws
public import Belay.Sqlite.Model.Expressions.RowwiseExprLaws
public import Belay.Sqlite.Model.Query.Calm.StatementCalmLaws

public section

set_option doc.verso true

/-! Row-wise expressions and the Boolean test for calm expressions. -/

namespace Belay.Sqlite.Model.Resolved

/-- Every row-wise expression is calm ({name}`Expr.Calm`): it has no fallible call, reads no clock and calls
no counter function. Proof sketch: induction over the expression; the parts of each form are calm. -/
theorem Expr.Rowwise.calm {expression : Expr} (rowwise : expression.Rowwise) : expression.Calm := by
  induction rowwise with
  | column => exact Expr.calm_column _
  | literal => exact Expr.calm_literal _
  | parameter => exact Expr.calm_parameter _
  | compare | and | or | not | isNull =>
    refine ⟨?_, ?_, fun kind => ?_⟩ <;>
      rw [Expr.any_step] <;>
      simp_all [Expr.Calm, Expr.isFallibleCall_step, Expr.readsClockHere_step, Expr.readsCounterHere_step]

/-- Whether a resolved expression is calm by its form: it has no fallible call, no read of the clock and
no call of a counter function ({name}`Expr.Calm` as a computation). -/
def Expr.calmCheck (expression : Expr) : Bool :=
  !expression.any Expr.isFallibleCall && !expression.any Expr.readsClockHere && !expression.any Expr.isCounter

/-- For every expression that passes {name}`Expr.calmCheck`, the expression is calm. Proof sketch: a node
that calls a counter function of some kind is a counter node ({name}`Expr.any_mono`). -/
theorem Expr.calm_of_calmCheck {expression : Expr} (checked : expression.calmCheck = true) : expression.Calm := by
  simp only [Expr.calmCheck, Bool.and_eq_true, Bool.not_eq_true'] at checked
  refine ⟨checked.1.1, checked.1.2, fun kind => ?_⟩
  cases found : expression.any (Expr.readsCounterHere kind)
  · rfl
  · have counter := Expr.any_mono _ Expr.isCounter (Expr.isCounter_of_readsCounterHere kind) expression found
    rw [checked.2] at counter
    cases counter

end Belay.Sqlite.Model.Resolved
