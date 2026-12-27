import Belay.Sqlite.Model

set_option doc.verso true

/-! Exercise TimedRow.project with a skipped operand and a row-dependent
clock alongside an expression saved at its first evaluation. -/

namespace TimedRowExamples
open Belay.Core.Effects Belay.Sqlite.Model Belay.Sqlite.Model.Resolved

/-- Midnight UTC at the Unix epoch, in Julian milliseconds. -/
private def epoch : Int := 210866760000000

/-- A checked time source for just one step. -/
private def row (now : Option Int) (cells : List Value := []) : TimedRow where
  context := EvalContext.plain 0
  cells := cells
  source := fun q => do
    let x ← now
    if h : q.kind.permits x then some ⟨x, h⟩ else none
  cached := fun path _ => path == [1, 0]

/-- Each execution has its own cache. -/
private def start : StepClock Value := StepClock.start RequestRoots.empty.automatic.1

/-- A non-null first column skips the clock and a null column reaches it. -/
private def fallback : Expr := .coalesce (.column 0) (.now .timestamp)

/-- Row-dependent conversion of the current time. -/
private def dynamic : Expr := .date .unixepoch (.cons (.column 0) .nil)

#guard (row none [.integer 3]).project [0] fallback start matches .ok ((.integer 3, .none), _)
#guard (row none [.null]).project [0] fallback start matches .error (.missing _)
#guard (row none [.integer 2440588]).project [1] dynamic start matches .ok ((.integer 43200, .none), _)
#guard (row none [.text [110,111,119]]).project [1] dynamic start matches .error (.missing _)
#guard (row none).project [2] (.scalar .iif (.cons (.literal (.integer 0))
  (.cons (.now .time) (.cons (.literal (.integer 8)) .nil)))) start matches .ok ((.integer 8, .none), _)

/-- Reaching a cached keyword for the first time on step one must not
use the skipped step's time. A different expression can read step two. -/
private def sample : Except DemandFailure Bool := do
  let (_, t) ← (row none [.integer 3]).project [0] fallback start
  let (a, u) ← (row epoch [.null]).project [0] fallback t.advance
  let (b, v) ← (row none [.null]).project [0] fallback u.advance
  let (c, _) ← (row (some (epoch + 2000)) [.text [110,111,119]]).project [1] dynamic v
  return a == b && a.1 == TimeKeyword.timestamp.value epoch && c.1 == .integer 2

#guard sample matches .ok true

/-- Reusing the outer date result must skip even the inner clock argument. -/
private def cachedDate : Except DemandFailure Bool := do
  let expr := Expr.date .unixepoch (.cons (.now .timestamp) .nil)
  let (a,t) ← (row epoch).project [1,0] expr start
  let (b,_) ← (row none).project [1,0] expr t.advance
  return a == b && a.1 == .integer 0

/-- SQLite cannot take the absolute value of the smallest signed integer. -/
private def overflow := Expr.scalar .abs (.cons (.literal (.integer (-9223372036854775808))) .nil)

#guard cachedDate matches .ok true
#guard (row none).project [1] (.coalesce overflow (.now .time)) start matches .error (.fault .must)
#guard (row none).project [1] (.date .date (.cons overflow .nil)) start matches .error (.fault .must)
#guard (row none [.integer 0]).project [1] (.and (.column 0) (.now .time)) start
  matches .error (.missing _)

#guard (row none).project [] (.and (.literal (.integer 0)) dynamic) start
  matches .ok ((.integer 0, .none), _)
#guard (row none).project [] (.or dynamic (.literal (.integer 2))) start
  matches .ok ((.integer 1, .none), _)
#guard (row none [.text [110,111,119]]).project [] (.or dynamic (.literal (.integer 2147483648))) start
  matches .error (.missing _)

end TimedRowExamples
