module

public import Belay.Sqlite.Model.Catalog.Database
public import Belay.Sqlite.Model.Catalog.ParentKeys
import all Belay.Sqlite.Model.Catalog.Database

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

end Belay.Sqlite.Model
