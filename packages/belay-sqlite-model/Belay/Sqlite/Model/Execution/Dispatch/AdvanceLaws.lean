module

public import Belay.Sqlite.Model.Execution.Dispatch.AdvanceRun
public import Belay.Sqlite.Model.Execution.Dispatch.SqlAdvance
public import Belay.Sqlite.Model.Execution.Dispatch.StatementStep
import Belay.Sqlite.Model.Execution.State.SqlCountedLaws
import all Belay.Sqlite.Model.Execution.Dispatch.AdvanceRun
import all Belay.Sqlite.Model.Execution.Dispatch.SqlAdvance
import all Belay.Sqlite.Model.Execution.Dispatch.SupportedSql

public section

set_option doc.verso true

/-! Laws connecting one-statement transitions with their effect, counters, and subsequent connection state. -/

namespace Belay.Sqlite.Model

/-- For every position, statement, values, state and next state: if {name}`advance` continues
with the next state, then {name}`advanceWith` of the effect ({name}`literalStep`) continues with a
state, and the next state is that state with the counters after the counts of the run. Proof
sketch: {name}`SqlTransition.counted_eq_next`. -/
theorem advance_eq_next {position : Nat} {statement : Resolved.Statement} {parameters : List Value} {state next : SqlState}
    (continued : advance position statement parameters state = .next next) :
    ∃ transitioned, advanceWith position statement state
        ((SqlState.statementRun state (state.clock position) parameters statement).effect) = .next transitioned ∧
      next = { transitioned with
        counters := transitioned.counters.apply (SqlState.statementRun state (state.clock position) parameters statement).counts } :=
  SqlTransition.counted_eq_next.mp continued

end Belay.Sqlite.Model
