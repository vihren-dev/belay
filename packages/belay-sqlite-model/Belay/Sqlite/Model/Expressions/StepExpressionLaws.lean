module

public import Belay.Sqlite.Model.Expressions.StepExpressions
import all Belay.Sqlite.Model.Expressions.StepExpressions

public section

set_option doc.verso true

/-! The projection fast path leaves ordinary evaluation and step state intact. -/

namespace Belay.Sqlite.Model.Resolved.TimedRow

/-- For every row, site and expression with {name}`Expr.readsClock` false,
{name}`resolve` is the pure return of the original expression. It preserves
every incoming step state and cannot raise {name}`DemandFailure`. The law
requires nothing of a clock-dependent expression.
Proof sketch: the entry guard succeeds before visiting any operand. -/
theorem resolve_free (r : TimedRow) (site : List Nat) (e : Expr)
    (h : e.readsClock = false) : r.resolve site e = pure e := by
  rw [resolve.eq_def]
  simp [h]

/-- For all rows, sites, expressions and steps, if {name}`Expr.readsClock`
is false, {name}`project` succeeds with the value and fault of
{name}`Expr.evaluate` and the original step state. No claim follows
when static analysis permits a clock read.
Proof sketch: substitute {name}`resolve_free` in {name}`project`. -/
theorem project_free (r : TimedRow) (site : List Nat) (e : Expr)
    (s : StepClock Value) (h : e.readsClock = false) :
    r.project site e s = .ok (e.evaluate r.context r.cells, s) := by
  unfold project
  rw [resolve_free r site e h]
  rfl

end Belay.Sqlite.Model.Resolved.TimedRow
