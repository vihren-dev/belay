module

public import Belay.Sqlite.Model.Execution.Dispatch.ScriptRun
public import Belay.Sqlite.Model.Execution.State.StatementClock
public import Belay.Sqlite.Model.Mutation.Writes.JsonReady
import Belay.Sqlite.Model.Mutation.Writes.DerivedColumnRowLaws
import all Belay.Sqlite.Model.Execution.Dispatch.PlainDeleteRuleLaws
import all Belay.Sqlite.Model.Execution.Dispatch.ScriptRun
import all Belay.Sqlite.Model.Execution.State.Clock
import all Belay.Sqlite.Model.Execution.State.StatementClock

public section

set_option doc.verso true

/-! A plain DELETE can run when it has its clock and counters and its filter is safe on the
stored rows and the empty row. These laws discharge the checks in the plain DELETE step rule. -/

namespace Belay.Sqlite.Model.PlainDeleteCoverage

/-- A DELETE without RETURNING passes the filter check if the filter is safe on the empty
row and on every stored row. Proof sketch: unfold the readiness check and apply
the supplied safety condition to every row. -/
theorem ready_of_rows {ctx : Resolved.EvalContext} {table : Table} {filter : Option Resolved.Expr}
    (safe : ∀ row ∈ [] :: table.rows.map Row.values, filter.toList.any (·.mayFailOn ctx row) = false) :
    deleteJsonReady ctx table filter [] = true := by
  exact deleteJsonReady_of_safe safe

/-- A statement without counter reads has no unknown counter. Proof sketch: rewrite the
read list to empty. -/
theorem no_counters (s : Resolved.Statement) (c : Counters) (empty : s.counterReads = []) :
    c.firstUnknown s.counterReads = none := by rw [empty, Counters.firstUnknown_nil]

/-- A statement without clock reads gets the constant clock value zero. Proof sketch:
simplify the statement clock using the no-read flag. -/
theorem timed_without_read {s : Resolved.Statement} (h : s.readsClock = false) :
    statementClock clock index s = some 0 := by simp [statementClock, h]
/-- A clock-reading statement gets the supplied clock value at its statement index.
Proof sketch: unfold the statement clock and use the supplied clock. -/
theorem timed_with_clock {s : Resolved.Statement} (h : s.readsClock = true)
    (known : clock = some f) : statementClock clock index s = some (f index) := by
  simp [statementClock, h, known]
/-- A statement that reads only changes() has its counter when the change count is known.
Proof sketch: reduce the counter lookup to the known changes count. -/
theorem changes_known {s : Resolved.Statement} {c : Counters}
    (reads : s.counterReads = [.changes]) (known : c.changes = some n) :
    c.firstUnknown s.counterReads = none := by rw [reads, Counters.firstUnknown_changes known]

end Belay.Sqlite.Model.PlainDeleteCoverage
