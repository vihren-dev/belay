module

public import Belay.Sqlite.Model.Catalog.DatabaseFacts
import all Belay.Sqlite.Model.Catalog.DatabaseFacts
import all Belay.Sqlite.Model.Catalog.Database
import Belay.Sqlite.Model.Catalog.CatalogStepLaws

import all Belay.Sqlite.Model.Catalog.ParentKeys
public import Belay.Sqlite.Model.Catalog.ParentKeys

public section

set_option doc.verso true

namespace Belay.Sqlite.Model

/-- For every raw database, position below the number of its row lists and rows: the rows at the
position, after {name}`Database.setRows` at it, are the supplied rows. Proof sketch:
{lit}`List.set` stores the rows at a position below the length. -/
theorem Database.rows_getD_setRows {raw : Database} {position : Nat} (rows : List Row)
    (aligned : position < raw.rows.length) : (raw.setRows position rows).rows.getD position [] = rows := by
  simp [Database.setRows, List.getD_eq_getElem?_getD, List.getElem?_set_self aligned]

/-- For every raw database whose row lists match its catalog, and every table that the lookup of the
catalog finds: the position of the table is below the number of row lists. Proof sketch: the lookup
gives an object of the catalog at the position, so the position is below the length of the catalog,
which is the length of the row lists. -/
theorem Database.position_lt_rows {raw : Database} (shaped : raw.RowsShaped) {name : Identifier}
    {position : Nat} {table : CatalogTable} (found : raw.catalog.findTable name = some (position, table)) :
    position < raw.rows.length := by
  obtain ⟨object, atPosition, -⟩ := Catalog.findTable_some _ _ _ _ found
  rw [shaped.1]
  exact (List.getElem?_eq_some_iff.1 atPosition).1

/-- For every database, name, position and catalog table that the lookup of the catalog finds, the
database has the table at that position: the catalog table with the stored rows of the position.
Proof sketch: {name}`Catalog.findTable_some` gives the object of the catalog at the position, which
is a table; unfold {name}`Database.table` and {name}`Catalog.tableAt`. -/
theorem Database.table_of_findTable (database : Database) (name : Identifier) (position : Nat) (shape : CatalogTable)
    (found : database.catalog.findTable name = some (position, shape)) :
    database.table position = some { shape, rows := database.rows.getD position [] } := by
  obtain ⟨⟨objectName, objectEntry⟩, atPosition, entry, -⟩ := Catalog.findTable_some _ _ _ _ found
  cases entry
  simp [Database.table, Catalog.tableAt, atPosition]

/-- For every catalog, name, position and table: if {name}`Catalog.findTable` finds the table of the
name at the position, then {name}`Catalog.tableAt` gives the table at the position. Proof sketch:
{name}`Catalog.findTable_some` gives the object at the position, and its entry is the table. -/
theorem Catalog.tableAt_of_findTable {catalog : Catalog} {name : Identifier} {position : Nat}
    {table : CatalogTable} (found : catalog.findTable name = some (position, table)) :
    catalog.tableAt position = some table := by
  obtain ⟨object, atPosition, entry, _⟩ := Catalog.findTable_some catalog name position table found
  unfold Catalog.tableAt
  rw [atPosition]
  rcases object with ⟨objectName, objectEntry⟩
  simp only at entry
  subst entry
  rfl

end Belay.Sqlite.Model
