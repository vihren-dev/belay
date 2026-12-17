module

public import Belay.Sqlite.Model.Forms.SyntaxPragma
import all Belay.Sqlite.Model.Forms.SyntaxPragma

public section

set_option doc.verso true

/-! A pragma that writes a setting cannot belong to a read-only script. -/

namespace Belay.Sqlite.Model.Syntax

/-- Supplying a value makes a setting pragma a write.
Proof sketch: the optional value is present, so the read-only test fails. -/
theorem Pragma.readsOnly_setting_some (setting : PragmaSetting) (value : Bool) :
    (Pragma.setting setting (some value)).readsOnly = false := by rfl

end Belay.Sqlite.Model.Syntax
