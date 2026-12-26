module

public import Belay.Sqlite.Model.Bags.Point
public import Belay.Sqlite.Model.Catalog.Exec

public section

set_option doc.verso true

/-! Extract a physical table image from delayed rowid assignments. -/

namespace Belay.Sqlite.Model

/-- An assignment describes a table with nonnegative rowids. A payload
includes every column, even when the query projects only one. -/
abbrev RowAssignment := Bags.Assignment (List Value)

/-- Reconstruct the physical rows in increasing key order. Pins can arrive
in any order, and a deletion may leave a hole in the sequence. -/
@[expose] def RowAssignment.witness (s : RowAssignment) : List Row :=
  (s.sample.mergeSort fun a b => a.1 <= b.1).map fun entry => ⟨entry.1, entry.2⟩

end Belay.Sqlite.Model
