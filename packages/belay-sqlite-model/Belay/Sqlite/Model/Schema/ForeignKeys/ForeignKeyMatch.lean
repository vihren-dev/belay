import Belay.Sqlite.Model.Schema.Rows.LiteralData
import Belay.Sqlite.Model.Resolution.Exec

set_option doc.verso true

/-! When a parent row changes, SQLite scans its children ({lit}`fkScanChildren`)
and selects the rows for a foreign-key action ({lit}`fkActionTrigger`). Each
pair compares as {lit}`parent = child` with the affinity of both columns and
the parent's collation. An update action also compares the old and new parent
keys under that collation (ADR 0018, D4).

Checked natively: over {lit}`p(k TEXT UNIQUE)` and {lit}`c(x INTEGER REFERENCES p(k))` with the
rows {lit}`'1'` and {lit}`'01'` of {lit}`p` and {lit}`1` of {lit}`c`, the child finds the parent
{lit}`'1'`, but {lit}`DELETE FROM p WHERE k = '01'` fails: the scan finds the child of
{lit}`'01'` by its numeric value. -/

namespace Belay.Sqlite.Model

/-- The value of the parent key column of a pair in a parent row, with its affinity and
collation: the rowid with INTEGER affinity for a rowid key. -/
def parentCell (parent : CatalogTable) (key : ParentKey) (row : Row) (index : Nat) : Value × Affinity × Collation :=
  match key with
  | .rowid => (.integer row.rowid, .integer, .binary)
  | .columns pairs => match pairs[index]? with
    | none => (.null, .blob, .binary)
    | some (_, position) =>
      let column := parent.columns[position]?
      (row.values.getD position .null, (column.map (·.affinity)).getD .blob, (column.map (·.collation)).getD .binary)

/-- Whether a child row belongs to a parent row ({lit}`fkScanChildren`, and the {lit}`WHERE` of
an action): for each pair, {lit}`parent = child` is true, with the comparison affinity of the
parent column and the child column ({name}`comparisonAffinity`) and the parent's collation. -/
def childMatches (child parent : CatalogTable) (link : ForeignKeyLink) (key : ParentKey) (parentRow childRow : Row) :
    Bool :=
  (childPositions link key).zipIdx.all fun ((position : Nat), (index : Nat)) =>
    let (value, affinity, collation) := parentCell parent key parentRow index
    let childAffinity := ((child.columns[position]?).map CatalogColumn.affinity).getD Affinity.blob
    let (left, right) := Resolved.comparisonOperands (comparisonAffinity (some affinity) (some childAffinity)) value
      (childRow.values.getD position .null)
    LiteralData.keyCellsEqual left right collation

/-- Whether the parent key of a parent row is unchanged by an UPDATE, as the {lit}`WHEN` of an
{lit}`ON UPDATE` action reads it: each parent cell of the old row {lit}`IS` the cell of the new
row under the parent column's collation. -/
def keyUnchanged (parent : CatalogTable) (key : ParentKey) (old new : Row) : Bool :=
  let count := match key with
    | .rowid => 1
    | .columns pairs => pairs.length
  (List.range count).all fun index =>
    let (before, _, collation) := parentCell parent key old index
    let (after, _, _) := parentCell parent key new index
    (before == .null && after == .null) || LiteralData.keyCellsEqual before after collation

end Belay.Sqlite.Model
