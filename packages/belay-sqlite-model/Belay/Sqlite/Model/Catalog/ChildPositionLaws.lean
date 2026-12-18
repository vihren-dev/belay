module

public import Belay.Sqlite.Model.Catalog.ParentMapLaws
import all Belay.Sqlite.Model.Catalog.ParentMapLaws
import all Belay.Sqlite.Model.Catalog.ParentKeyLookup

public section

set_option doc.verso true

/-! Child positions in stored parent choices after a column move. -/

namespace Belay.Sqlite.Model

/-- For every move and parent key, moving the child positions preserves the rowid
choice or moves the first member of each column pair. Proof sketch: split on the key. -/
theorem ParentKey.mapChildren_eq (move : Nat → Nat) (key : ParentKey) :
    key.mapChildren move = match key with
    | .rowid => .rowid
    | .columns pairs => .columns (pairs.map fun pair => (move pair.1, pair.2)) := by
  cases key <;> rfl

/-- For every move and link, only a located parent has a key to move. The table
position stays the same. Proof sketch: split on the link. -/
theorem ParentLink.mapChildren_eq (move : Nat → Nat) (link : ParentLink) :
    link.mapChildren move = match link with
    | .located position key => .located position (key.mapChildren move)
    | .mismatch position => .mismatch position
    | .missing => .missing := by
  cases link <;> rfl

/-- For any two links, parent key and move, moving the declared columns and the
parent key moves the selected positions in order. Proof sketch: taking the first
column and projecting the first members of pairs both commute with the move. -/
theorem childPositions_mapChildren {link moved : ForeignKeyLink} {move : Nat → Nat}
    (found : ParentKey) (columns : moved.key.columns = link.key.columns.map move) :
    childPositions moved (found.mapChildren move) = (childPositions link found).map move := by
  cases found <;> simp [childPositions, ParentKey.mapChildren, columns, List.map_take, Function.comp_def]

/-- For every link and parent key, a rowid selects the first declared column
and an index selects the child positions in pair order. Proof sketch: unfold the selection. -/
theorem childPositions_eq (link : ForeignKeyLink) (key : ParentKey) :
    childPositions link key = match key with
    | .rowid => link.key.columns.take 1
    | .columns pairs => pairs.map (·.1) := by rfl

end Belay.Sqlite.Model
