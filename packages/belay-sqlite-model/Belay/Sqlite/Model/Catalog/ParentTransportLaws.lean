module

public import Belay.Sqlite.Model.Catalog.ForeignKeyMapping
import all Belay.Sqlite.Model.Catalog.ForeignKeyMapping

public section

set_option doc.verso true

namespace Belay.Sqlite.Model

/-- For every position map and parent link, transport moves the position of a
located or mismatched parent and preserves a missing parent. Proof sketch: split
on the three kinds of parent link. -/
theorem ParentLink.transport_eq (move : Nat → Nat) (link : ParentLink) :
    link.transport move = match link with
    | .located position key => .located (move position) key
    | .mismatch position => .mismatch (move position)
    | .missing => .missing := by
  cases link <;> rfl

end Belay.Sqlite.Model
