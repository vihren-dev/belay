module

public import Belay.Sqlite.Model.Execution.State.StatementClock
public import Belay.Sqlite.Model.Query.Calm.StatementQuietLaws
import all Belay.Sqlite.Model.Execution.State.StatementClock

import Belay.Sqlite.Model.Values.Core.CountersLaws

public section

set_option doc.verso true

/-! Quiet expressions and statements (ADR 0017, S4): an expression that reads no clock and calls no
counter function, though it may call a function that can fail. A statement whose expressions are quiet
passes the first two checks of the run of a statement (no clock read, no unknown counter read), so the
output of a quiet query statement is the output of its query or {lit}`Output.unmodeled`,
by the third check, which is about faults. -/

namespace Belay.Sqlite.Model.Resolved

/-- For every quiet statement, the statement reads no clock ({name}`Statement.readsClock`). Proof
sketch: apply {name}`Statement.Quiet.clockFree` to each expression. -/
theorem Statement.Quiet.readsClock {statement : Statement} (quiet : statement.Quiet) :
    statement.readsClock = false := by
  unfold Statement.readsClock
  simp only [List.any_eq_false]
  exact fun expression member => by simp [quiet.clockFree expression member]

/-- For every quiet statement, the statement reads no counter ({name}`Statement.counterReads` is
empty). Proof sketch: apply {name}`Statement.Quiet.counterFree`. -/
theorem Statement.Quiet.counterReads {statement : Statement} (quiet : statement.Quiet) :
    statement.counterReads = [] := by
  exact quiet.counterFree

/-- For every quiet statement and every counters, no counter that the statement reads is unknown
({name}`Counters.firstUnknown`), because it reads none. Proof sketch: it has no reads. -/
theorem Statement.Quiet.firstUnknown {statement : Statement} (quiet : statement.Quiet) (counters : Counters) :
    counters.firstUnknown statement.counterReads = none := by
  rw [quiet.counterReads, Counters.firstUnknown_nil]

end Belay.Sqlite.Model.Resolved
