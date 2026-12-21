module

import Belay.Sqlite.Model.Forms.ExprAnyLaws
import Belay.Sqlite.Model.Resolution.Write.StatementExpressionsLaws

import all Belay.Sqlite.Model.Query.Calm.StatementCalmLaws
public import Belay.Sqlite.Model.Query.Calm.StatementCalmLaws

public section

set_option doc.verso true

/-! Statements whose expressions never observe counters or the clock. -/

namespace Belay.Sqlite.Model.Resolved

/-- A quiet expression: none of its parts is a read of the clock ({name}`Expr.readsClockHere`) or a
call of a counter function ({name}`Expr.readsCounterHere`). A call of {lit}`abs` is quiet and not calm
({name}`Expr.Calm`), because {lit}`abs` can fail. -/
def Expr.Quiet (expression : Expr) : Prop :=
  expression.any Expr.readsClockHere = false ∧ ∀ kind, expression.any (Expr.readsCounterHere kind) = false

/-- A quiet statement: every expression that its evaluation reads is quiet ({name}`Expr.Quiet`,
{name}`Statement.clockExpressions`). A statement without expressions is quiet. -/
def Statement.Quiet (statement : Statement) : Prop :=
  ∀ expression ∈ statement.clockExpressions, expression.Quiet

/-- Every calm expression is quiet. Proof sketch: calm is the three conditions, and quiet is the last two. -/
theorem Expr.Calm.quiet {expression : Expr} (calm : expression.Calm) : expression.Quiet := ⟨calm.2.1, calm.2.2⟩

/-- Every calm statement is quiet. Proof sketch: {name}`Expr.Calm.quiet` for each expression. -/
theorem Statement.Calm.quiet {statement : Statement} (calm : statement.Calm) : statement.Quiet :=
  fun expression member => (calm expression member).quiet

/-- No expression of a quiet statement observes the clock.
Proof sketch: use the first component of expression quietness. -/
theorem Statement.Quiet.clockFree {statement : Statement} (quiet : statement.Quiet) :
    ∀ expression ∈ statement.clockExpressions, expression.readsClock = false := by
  intro expression member
  rw [Expr.readsClock_eq]
  exact (quiet expression member).1

/-- No expression of a quiet statement observes any counter.
Proof sketch: use the second component for each kind in the statement filter. -/
theorem Statement.Quiet.counterFree {statement : Statement} (quiet : statement.Quiet) :
    statement.counterReads = [] :=
  Statement.counterReads_nil fun expression member => (quiet expression member).2

end Belay.Sqlite.Model.Resolved
