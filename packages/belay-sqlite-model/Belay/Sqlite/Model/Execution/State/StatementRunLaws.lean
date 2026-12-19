module

public import Belay.Sqlite.Model.Execution.State.StatementRun
import all Belay.Sqlite.Model.Execution.State.StatementRun

public section

set_option doc.verso true

/-! The chosen execution belongs to the collection of possible statement effects. -/

namespace Belay.Sqlite.Model

/-- The effect of a run is one of its effects ({name}`StatementRun.effects`). Proof sketch: it is the
head of the list. -/
theorem StatementRun.effect_mem_effects (run : StatementRun) : run.effect ∈ run.effects :=
  List.mem_cons_self


end Belay.Sqlite.Model
