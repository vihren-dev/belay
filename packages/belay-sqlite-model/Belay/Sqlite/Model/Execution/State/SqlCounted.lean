module

public import Belay.Sqlite.Model.Execution.State.SqlState

public section

set_option doc.verso true

/-! This module applies statement counts to transitions that continue execution. -/

namespace Belay.Sqlite.Model

/-- The transition of a statement with the counts it gives the counters: a transition that
continues takes the counters after the counts ({name}`Counters.apply`); a halt stays. -/
def SqlTransition.counted (counts : Counts) : SqlTransition → SqlTransition
  | .next state => .next { state with counters := state.counters.apply counts }
  | .halt outcome => .halt outcome

end Belay.Sqlite.Model
