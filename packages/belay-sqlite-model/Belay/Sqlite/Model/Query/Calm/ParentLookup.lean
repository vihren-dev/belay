module

import Belay.Sqlite.Model.Query.Calm.RowChecks
public import Belay.Sqlite.Model.Resolution.Exec -- shake: keep

public section

set_option doc.verso true

/-! Foreign-key checks and writes look up a child's parent ({lit}`fkLookupParent`,
ADR 0018, D4). A rowid lookup requires an integer after NUMERIC affinity.
A column lookup uses the parent index's affinity and collation. For a new row
that references its own columns, SQLite also compares the child and parent
values of that row under BINARY without applying affinity. -/

namespace Belay.Sqlite.Model

/-- The values of the selected child columns of a row, in parent-key order. Missing cells
read NULL. {name}`childPositions` retains duplicate selections. -/
def childValues (link : ForeignKeyLink) (key : ParentKey) (values : List Value) : List Value :=
  (childPositions link key).map (values.getD · .null)

/-- Whether a selected child key value is NULL: use {name}`childValues` for a located parent,
including repeated child columns, and the declaration's columns when no comparison is selected.
A NULL in an unused declaration column does not exempt a located key. For example, a selected
projection {lit}`[x,x]` ignores NULL in {lit}`y`, as SQLite's {lit}`OP_IsNull` checks do. -/
def ForeignKeyLink.hasNull (link : ForeignKeyLink) (values : List Value) : Bool :=
  match link.parent with
  | .located _ key => (childValues link key values).any (· == .null)
  | .missing | .mismatch _ => link.key.columns.any fun position => values.getD position .null == .null

/-- The affinity of a parent index column, as {lit}`sqlite3IndexAffinityStr` gives it: NUMERIC
for INTEGER, REAL and NUMERIC columns, and the column's own affinity otherwise. -/
def indexAffinity (column : CatalogColumn) : Affinity :=
  if numericAffinity column.affinity then .numeric else column.affinity

/-- Whether a parent row has the key of the child values for a key of columns, as the index
lookup finds it: each child value with the {name}`indexAffinity` of its parent column equals
the parent cell under the parent column's collation ({name}`LiteralData.keyCellsEqual`). -/
def indexHolds (parent : CatalogTable) (pairs : List (Nat × Nat)) (values : List Value) (row : Row) : Bool :=
  (pairs.zip values).all fun ((_, position), value) => match parent.columns[position]? with
    | none => false
    | some column => LiteralData.keyCellsEqual (row.values.getD position .null) (Value.store (indexAffinity column) value)
        column.collation

/-- Whether the rows hold a parent row for the child row's values ({lit}`fkLookupParent`): for a
rowid key, a row whose rowid is the child value with NUMERIC affinity when that is an integer
({lit}`OP_MustBeInt`); for a key of columns, a row of {name}`indexHolds`. With a new row of a
table that references itself, the row is its own parent when each child value equals its own
parent value under {lit}`BINARY` without affinity. -/
def parentFound (parent : CatalogTable) (key : ParentKey) (link : ForeignKeyLink) (values : List Value)
    (rows : List Row) (itself : Option Row) : Bool :=
  let keyed := childValues link key values
  match key with
  | .rowid => match keyed.map numericStore with
    | [.integer rowid] => itself.any (·.rowid == rowid) || rows.any (·.rowid == rowid)
    | [] | [.null] | [.real _] | [.text _] | [.blob _] | _ :: _ :: _ => false
  | .columns pairs =>
    itself.any (fun row => (pairs.zip keyed).all fun ((_, position), value) =>
      LiteralData.keyCellsEqual value (row.values.getD position .null)) ||
    rows.any (indexHolds parent pairs keyed)

end Belay.Sqlite.Model
