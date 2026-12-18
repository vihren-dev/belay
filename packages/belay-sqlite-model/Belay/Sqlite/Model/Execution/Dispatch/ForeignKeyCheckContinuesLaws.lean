module

public import Belay.Sqlite.Model.Execution.Dispatch.ResolvedStepOutput
import all Belay.Sqlite.Model.Execution.Claims.QueryStepOutputLaws
import all Belay.Sqlite.Model.Execution.Dispatch.ForeignKeyPragmaQueryLaws
import all Belay.Sqlite.Model.Execution.Dispatch.SelectCalmRuleLaws
import all Belay.Sqlite.Model.Execution.Frame.ReadOnlyFrameLaws
import all Belay.Sqlite.Model.Execution.State.Clock
import all Belay.Sqlite.Model.Execution.State.Connection
import all Belay.Sqlite.Model.Execution.State.Output
import all Belay.Sqlite.Model.Execution.State.SqlState

public section

set_option doc.verso true

namespace Belay.Sqlite.Model

/-- For every connection, values and table choice, if the pragma gives rows
({lit}`rowsOn` is {lit}`some`, so exactly one table gives rows or none does), the output of the resolved
pragma is no error and no stop of the model. In plain words, a foreign-key check whose rows the model
generates has rows or none, and never fails. Proof sketch: the output is the rows of the calm query
({name}`resolvedStepOutput_calm_unordered`), which are neither an error nor a stop. -/
theorem resolvedStepOutput_keyCheck_rows (index : Nat) (connection : Connection) (parameters : List Value)
    (table : Option Nat) (rows : List (List Value))
    (found : (Resolved.PragmaRows.foreignKeyCheck table).rowsOn connection.state.database = some rows) :
    (resolvedStepOutput none index connection parameters (keyCheckQuery table)).isError = false ∧
      ∀ reason, resolvedStepOutput none index connection parameters (keyCheckQuery table) ≠ .unmodeled reason := by
  rw [resolvedStepOutput_keyCheck_bag index connection parameters table rows found]
  exact ⟨rfl, fun _ => nofun⟩

end Belay.Sqlite.Model
