module

public import Belay.Sqlite.Model.Values.Core.Identifier
import all Belay.Sqlite.Model.Values.Core.Identifier

public section

set_option doc.verso true

/-! Laws for identifier equality. -/

namespace Belay.Sqlite.Model

/-- For every identifier, {name}`Identifier.sameName` returns true when both arguments are that
identifier. Proof sketch: the folded byte list equals itself. -/
@[simp] theorem Identifier.sameName_self (name : Identifier) : name.sameName name = true := by
  simp [Identifier.sameName]

end Belay.Sqlite.Model
