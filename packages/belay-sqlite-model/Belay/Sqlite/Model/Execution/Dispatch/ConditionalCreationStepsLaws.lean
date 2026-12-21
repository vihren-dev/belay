module

public import Belay.Sqlite.Model.Execution.Dispatch.ScriptRun
import all Belay.Sqlite.Model.Execution.Dispatch.AdvanceRun
import all Belay.Sqlite.Model.Execution.Dispatch.CatalogChangeRulesLaws
import all Belay.Sqlite.Model.Execution.Dispatch.CreateIndexSuccessLaws
import all Belay.Sqlite.Model.Execution.Dispatch.ScriptRun
import all Belay.Sqlite.Model.Execution.Dispatch.StatementStep
import all Belay.Sqlite.Model.Execution.Frame.FailedStepFrameLaws
import all Belay.Sqlite.Model.Execution.State.Clock
import all Belay.Sqlite.Model.Execution.State.Connection
import all Belay.Sqlite.Model.Execution.State.Output
import all Belay.Sqlite.Model.Execution.State.RunMessages
import all Belay.Sqlite.Model.Execution.State.SqlState
import all Belay.Sqlite.Model.Execution.State.StatementRun

public section

set_option doc.verso true

/-! Steps at equal resolutions have the same behavior on a connection. -/

namespace Belay.Sqlite.Model

/-- For every context, clock, statement index, connection, bound values and two statements
that resolve to the same result on the connection, one step of each is the same. Proof
sketch: unfold the step and rewrite both resolutions with the supplied equality. -/
theorem runScriptStep_congr_resolve {context : ResolveContext} {clock : Option Clock} {index : Nat}
    {connection : Connection} {first second : Syntax.Statement} {parameters : List Value}
    (same : resolveStatement context connection.resolveState first =
      resolveStatement context connection.resolveState second) :
    runScriptStep context clock index connection first parameters =
      runScriptStep context clock index connection second parameters := by
  simp only [runScriptStep, runScriptStepWith, same]

end Belay.Sqlite.Model
