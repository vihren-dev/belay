module

public import Belay.Sqlite.Model.Execution.State.StatementClock
public import Belay.Sqlite.Model.Query.Calm.StatementCalmLaws
import Belay.Sqlite.Model.Query.Calm.StatementQuietLaws
public import Belay.Sqlite.Model.Resolution.Exec
import all Belay.Sqlite.Model.Execution.State.StatementClock

import Belay.Sqlite.Model.Values.Core.CountersLaws

public section

set_option doc.verso true

/-! Calm expressions and statements (ADR 0017, S4): an expression that has no fallible call, reads
no clock and calls no counter function. These syntactic conditions let query-output laws
discharge the corresponding runtime checks without assumptions about a clock or counter values. -/

namespace Belay.Sqlite.Model.Resolved

/-- For every calm statement, the statement reads no clock ({name}`Statement.readsClock`). Proof
sketch: a clock read is a part of an expression that reads the clock, which the calm expression
lacks. -/
theorem Statement.Calm.readsClock {statement : Statement} (calm : statement.Calm) : statement.readsClock = false := by
  unfold Statement.readsClock
  simp only [List.any_eq_false]
  exact fun expression member => by simp [calm.quiet.clockFree expression member]

/-- For every calm statement, the statement reads no counter ({name}`Statement.counterReads` is
empty). Proof sketch: a counter that the statement reads is a part of one of its expressions that
calls the counter function, which a calm expression lacks. -/
theorem Statement.Calm.counterReads {statement : Statement} (calm : statement.Calm) : statement.counterReads = [] := by
  exact calm.quiet.counterFree

/-- For every calm statement and every counters, no counter that the statement reads is unknown
({name}`Counters.firstUnknown`), because it reads none. Proof sketch: use the empty list ({name}`Statement.Calm.counterReads`). -/
theorem Statement.Calm.firstUnknown {statement : Statement} (calm : statement.Calm) (counters : Counters) :
    counters.firstUnknown statement.counterReads = none := by
  rw [calm.counterReads, Counters.firstUnknown_nil]

end Belay.Sqlite.Model.Resolved
