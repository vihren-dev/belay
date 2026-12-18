module

public import Belay.Sqlite.Model.Exec -- shake: keep (ADR 0036 D4)
public import Lean.Data.Json.FromToJson.Basic

public section

set_option doc.verso true

open Belay.Sqlite.Model

namespace Belay.Sqlite.Model

deriving instance Lean.FromJson, Lean.ToJson for Counters

end Belay.Sqlite.Model
