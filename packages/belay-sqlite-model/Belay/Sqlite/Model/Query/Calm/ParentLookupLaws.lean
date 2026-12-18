module

public import Belay.Sqlite.Model.Query.Calm.ForeignKeySatisfied
public import Belay.Sqlite.Model.Query.Calm.ParentLookup
public import Belay.Sqlite.Model.Query.Calm.RowChecks
import all Belay.Sqlite.Model.Query.Calm.ParentLookup
import all Belay.Sqlite.Model.Query.Calm.ForeignKeySatisfied

public section

set_option doc.verso true

/-! The data read by a foreign-key lookup, for frame and schema-change proofs. -/

namespace Belay.Sqlite.Model

/-- For any link, key and cells, the selected positions read missing cells as NULL. Proof
sketch: unfold {name}`childValues`. -/
theorem childValues_eq (link : ForeignKeyLink) (key : ParentKey) (values : List Value) :
    childValues link key values =
      (childPositions link key).map (values.getD · .null) := by rfl

/-- For any link and cells, the NULL test uses selected positions for a located parent and
declared positions otherwise. Proof sketch: unfold {name}`ForeignKeyLink.hasNull`. -/
theorem ForeignKeyLink.hasNull_eq (link : ForeignKeyLink) (values : List Value) :
    ForeignKeyLink.hasNull link values =
      match link.parent with
      | .located _ key => (childValues link key values).any (· == .null)
      | .missing | .mismatch _ => link.key.columns.any fun position => values.getD position .null == .null := by rfl

/-- For every column, a numeric affinity becomes NUMERIC for an index lookup and other
affinities stay the same. Proof sketch: unfold {name}`indexAffinity`. -/
theorem indexAffinity_eq (column : CatalogColumn) :
    indexAffinity column =
      if numericAffinity column.affinity then .numeric else column.affinity := by rfl

/-- For every parent, pairs, values and row, the lookup compares each paired cell using the
parent affinity and collation. Proof sketch: unfold {name}`indexHolds`. -/
theorem indexHolds_eq (parent : CatalogTable) (pairs : List (Nat × Nat)) (values : List Value) (row : Row) :
    indexHolds parent pairs values row =
      (pairs.zip values).all fun ((_, position), value) => match parent.columns[position]? with
        | none => false
        | some column => LiteralData.keyCellsEqual (row.values.getD position .null) (Value.store (indexAffinity column) value)
            column.collation := by rfl

/-- For every lookup, the rowid case compares a single integer and the index case checks the
self row or a stored parent row. Proof sketch: unfold {name}`parentFound`. -/
theorem parentFound_eq (parent : CatalogTable) (key : ParentKey) (link : ForeignKeyLink) (values : List Value)
    (rows : List Row) (itself : Option Row) :
    parentFound parent key link values rows itself =
      let keyed := childValues link key values
      match key with
      | .rowid => match keyed.map numericStore with
        | [.integer rowid] => itself.any (·.rowid == rowid) || rows.any (·.rowid == rowid)
        | [] | [.null] | [.real _] | [.text _] | [.blob _] | _ :: _ :: _ => false
      | .columns pairs =>
        itself.any (fun row => (pairs.zip keyed).all fun ((_, position), value) =>
          LiteralData.keyCellsEqual value (row.values.getD position .null)) ||
        rows.any (indexHolds parent pairs keyed) := by rfl

/-- For every database and position, a missing table contributes no rows and a present table
contributes its stored rows. Proof sketch: unfold {name}`Database.rowsAt`. -/
theorem Database.rowsAt_eq (database : Database) (position : Nat) :
    Database.rowsAt database position =
      ((database.table position).map (·.rows) |>.getD []) := by rfl

/-- For every database, link and row, satisfaction requires a NULL key cell or a successful
lookup in a located parent. Proof sketch: unfold {name}`ForeignKeyLink.satisfied`. -/
theorem ForeignKeyLink.satisfied_eq (database : Database) (link : ForeignKeyLink) (row : Row) :
    ForeignKeyLink.satisfied database link row =
      (link.hasNull row.values || match link.parent with
        | .located parent key => match database.catalog.tableAt parent with
          | some shape => parentFound shape key link row.values (database.rowsAt parent) none
          | none => false
        | .mismatch _ | .missing => false) := by rfl

end Belay.Sqlite.Model
