module

public import Belay.Sqlite.Model.Values.Exec -- shake: keep (ADR 0036 D4)
import all Belay.Sqlite.Model.Execution.Claims.OutputRepr
import all Belay.Sqlite.Model.Execution.Dispatch.ScriptRun

public section

set_option doc.verso true

/-! This module formats values and outputs as rows of table text. -/

namespace Belay.Sqlite.Model

/-- The value as a cell of a table: a text as its characters, without quotes; NULL as
{lit}`NULL`; another value as {name}`Value.display` shows it. -/
def Value.cellText : Value → String
  | .null => "NULL"
  | .text bytes => match String.fromUTF8? ⟨bytes.toArray⟩ with
    | some decoded => decoded
    | none => s!"text x'{hexBytes bytes}'"
  | value@(.integer _) | value@(.real _) | value@(.blob _) => toString (Value.display value)

end Belay.Sqlite.Model
