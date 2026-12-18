module

public import Belay.Sqlite.Model.Catalog.Database
public import Belay.Sqlite.Model.Catalog.ParentKeys
import all Belay.Sqlite.Model.Catalog.Database

import all Belay.Sqlite.Model.Catalog.ParentKeys

public section

set_option doc.verso true

/-! Proofs about reading a table at a known position for clients reasoning about schema changes. -/

namespace Belay.Sqlite.Model

/-- For every database and position of a table in it, the catalog has that table's entry at the position
({name}`Catalog.tableAt`). Proof sketch: {name}`Database.table` maps the entry of the catalog. -/
theorem Database.tableAt_of_table {database : Database} {target : Nat} {table : Table}
    (present : database.table target = some table) : database.catalog.tableAt target = some table.shape := by
  unfold Database.table at present
  cases found : database.catalog.tableAt target with
  | none => simp [found] at present
  | some shape => simp [found] at present; rw [← present]

/-- For every table and predicate, filtering the table keeps precisely the rows selected
by the predicate, in their original order. Proof sketch: project the updated rows field. -/
theorem Table.filterRows_rows (table : Table) (keep : Row → Bool) :
    (table.filterRows keep).rows = table.rows.filter keep := by rfl

/-- At every catalog position, {name}`Catalog.tableAt` returns the shape of the table
there, or none if the position is absent or holds a different object.
Proof sketch: unfold the lookup and retain its cases on the catalog entry. -/
theorem Catalog.tableAt_eq (catalog : Catalog) (position : Nat) :
    catalog.tableAt position =
    match catalog[position]? with
    | some { entry := .table table, .. } => some table
    | some { entry := .index _, .. } | some { entry := .view _, .. } | some { entry := .trigger _, .. } => none
    | none => none := by rfl

/-- At every position, {name}`Database.table` pairs the table shape with the stored rows,
defaulting to an empty list if no row list exists. A position without a table has no view.
Proof sketch: unfold the table lookup. -/
theorem Database.table_eq (database : Database) (position : Nat) :
    database.table position = (database.catalog.tableAt position).map fun shape =>
      { shape, rows := database.rows.getD position [] } := by rfl

/-- For every row and list of extra cells, appending cells keeps the rowid
and extends the values in order. Proof sketch: unfold the row update. -/
theorem Row.appendValues_eq (row : Row) (extra : List Value) :
    row.appendValues extra = { row with values := row.values ++ extra } := by rfl

end Belay.Sqlite.Model
