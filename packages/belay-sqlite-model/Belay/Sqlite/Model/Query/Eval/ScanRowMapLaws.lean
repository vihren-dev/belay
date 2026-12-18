module

import Belay.Sqlite.Model.Bags.CollectionLaws
import all Belay.Sqlite.Model.Query.Eval.QueryEval
import all Belay.Sqlite.Model.Query.Eval.QueryLaws
import all Belay.Sqlite.Model.Query.Eval.SelectWindowRulesLaws
public import Belay.Sqlite.Model.Query.Eval.QueryEval

public section

set_option doc.verso true

/-! The full scan of a table whose rows are mapped by a function (ADR 0017, S6). A migration that
rewrites each row of a table, for example by appending a derived cell, keeps the scan order when the
rewrite keeps each rowid and each primary-key cell. Then the scan of the new table is the scan of
the old table with the same rewrite. The stable sort that gives the scan order commutes with the map
when the comparison on the mapped items agrees with the comparison on the old items. -/

namespace Belay.Sqlite.Model
open Resolved

/-- For every table, shape and row map: if the shape has the same {lit}`WITHOUT ROWID` mode, primary key
and key direction as the table; the map keeps the rowid of each row; the key columns of the shape have the
collations of the key columns of the table; and the map keeps each primary-key cell of each row, then the
full scan ({name}`Table.scanRows`) of the table with the shape and the mapped rows is the scan of the table
with the map applied. In plain words, a rewrite that keeps rowids and key cells keeps the scan order, for a
rowid table and for a {lit}`WITHOUT ROWID` table, whatever the order of the stored rows. Proof sketch: the
scan is a stable sort; the comparison of two mapped rows is the comparison of the old rows because it reads
only the rowid, or the key cells with the directions and collations, and {name}`stableSort_map` commutes the
sort with the map. -/
theorem Table.scanRows_map (table : Table) (shape : CatalogTable) (transform : Row → Row)
    (mode : shape.withoutRowid = table.shape.withoutRowid)
    (key : shape.primaryKey = table.shape.primaryKey)
    (direction : shape.primaryKeyDescending = table.shape.primaryKeyDescending)
    (collations : ∀ position ∈ table.shape.primaryKey,
      shape.columns[position]?.map (·.collation) = table.shape.columns[position]?.map (·.collation))
    (rowids : ∀ row ∈ table.rows, (transform row).rowid = row.rowid)
    (cells : ∀ row ∈ table.rows, ∀ position ∈ table.shape.primaryKey,
      (transform row).values.getD position .null = row.values.getD position .null) :
    ({ shape, rows := table.rows.map transform } : Table).scanRows = table.scanRows.map transform := by
  have directions : shape.primaryKey.map (fun position =>
      (shape.primaryKeyDescending, (shape.columns[position]?.map (·.collation)).getD .binary)) =
      table.shape.primaryKey.map (fun position =>
        (table.shape.primaryKeyDescending, (table.shape.columns[position]?.map (·.collation)).getD .binary)) := by
    rw [key, direction]
    apply List.map_congr_left
    intro position member
    rw [collations position member]
  unfold Table.scanRows
  simp only [mode]
  split
  · rw [directions]
    apply stableSort_map (fun row : Row => row ∈ table.rows) _ _ _ ?_ table.rows (fun _ member => member)
    intro first firstMember second secondMember
    have keyCells (row : Row) (member : row ∈ table.rows) :
        ({ shape, rows := table.rows.map transform } : Table).keyCells (transform row) = table.keyCells row := by
      simp only [Table.keyCells, key]
      exact List.map_congr_left fun position inKey => cells row member position inKey
    rw [keyCells first firstMember, keyCells second secondMember]
  · apply stableSort_map (fun row : Row => row ∈ table.rows) _ _ _ ?_ table.rows (fun _ member => member)
    intro first firstMember second secondMember
    rw [rowids first firstMember, rowids second secondMember]

/-- For every table, shape and row map under the premises of {name}`Table.scanRows_map`, the source rows
of the table with the shape and the mapped rows are the cells of the mapped scan of the table. Proof
sketch: {name}`Table.scanRows_map`, then the definition of {name}`sourceRows`. -/
theorem sourceRows_map (table : Table) (shape : CatalogTable) (transform : Row → Row)
    (mode : shape.withoutRowid = table.shape.withoutRowid)
    (key : shape.primaryKey = table.shape.primaryKey)
    (direction : shape.primaryKeyDescending = table.shape.primaryKeyDescending)
    (collations : ∀ position ∈ table.shape.primaryKey,
      shape.columns[position]?.map (·.collation) = table.shape.columns[position]?.map (·.collation))
    (rowids : ∀ row ∈ table.rows, (transform row).rowid = row.rowid)
    (cells : ∀ row ∈ table.rows, ∀ position ∈ table.shape.primaryKey,
      (transform row).values.getD position .null = row.values.getD position .null) :
    sourceRows ({ shape, rows := table.rows.map transform } : Table) =
      table.scanRows.map fun row => (transform row).values := by
  rw [sourceRows, Table.scanRows_map table shape transform mode key direction collations rowids cells,
    List.map_map]
  rfl

end Belay.Sqlite.Model
