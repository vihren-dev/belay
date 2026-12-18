module

public import Belay.Sqlite.Model.Forms.PragmaWidth
import all Belay.Sqlite.Model.Forms.PragmaWidth

public section

namespace Belay.Sqlite.Model.Resolved

/-- A foreign key check always reports the child, rowid, parent and key number. -/
theorem PragmaRows.width_foreignKeyCheck (table : Option Nat) :
    (PragmaRows.foreignKeyCheck table).width = 4 := by rfl

end Belay.Sqlite.Model.Resolved
