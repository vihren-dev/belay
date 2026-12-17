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

/-- For any two identifiers, {name}`Identifier.sameName` compares their ASCII-folded bytes.
Proof sketch: this is the defining comparison. -/
theorem Identifier.sameName_eq (left right : Identifier) :
    left.sameName right = (left.folded == right.folded) := by rfl

end Belay.Sqlite.Model
