module

public import Belay.Sqlite.Model.Execution.State.StatementRun
import all Belay.Sqlite.Model.Execution.Dispatch.StatementStep
import all Belay.Sqlite.Model.Execution.State.KeyRun
import all Belay.Sqlite.Model.Execution.State.Outcome
import all Belay.Sqlite.Model.Execution.State.StatementRun

public section

set_option doc.verso true

/-! A statement run built from a key check has no alternative executions. -/

namespace Belay.Sqlite.Model

/-- For every run that {name}`StatementRun.withKeys` builds, the run has no alternative. Proof sketch:
the cases of the optional run of the keys build a run with the default alternatives. -/
theorem StatementRun.withKeys_alternatives (effect : Effect) (ready : Bool) (counts : Counts) (keys : Option KeyRun) :
    (StatementRun.withKeys effect ready counts keys).alternatives = [] := by
  cases keys <;> rfl

end Belay.Sqlite.Model
