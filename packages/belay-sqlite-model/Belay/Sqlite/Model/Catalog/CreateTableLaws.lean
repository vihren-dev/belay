module

public import Belay.Sqlite.Model.Catalog.DatabaseFacts
public import Belay.Sqlite.Model.Catalog.Catalog
public import Belay.Sqlite.Model.Catalog.ParentKeys
import all Belay.Sqlite.Model.Catalog.DatabaseFacts
import all Belay.Sqlite.Model.Catalog.Catalog
import all Belay.Sqlite.Model.Catalog.Database
import all Belay.Sqlite.Model.Catalog.ParentKeys
import Belay.Sqlite.Model.Catalog.DatabaseFactsLaws
import Belay.Sqlite.Model.Catalog.RowsShapedLaws
import Belay.Sqlite.Model.Catalog.TableChangesLaws

public section

set_option doc.verso true

namespace Belay.Sqlite.Model

/-- For any profile, catalog and database, conformance requires the given catalog
and an admitted database. Proof sketch: unfold the definition. -/
theorem Conforms_iff (profile : Profile) (catalog : Catalog) (database : Database) :
    Conforms profile catalog database ↔ database.catalog = catalog ∧ database.Admitted profile := Iff.rfl

/-- For every catalog, name, table and position below the catalog length,
{name}`Catalog.createTable` keeps the entry at the position. -/
theorem Catalog.tableAt_createTable_below (catalog : Catalog) (name : Identifier) (table : CatalogTable)
    {position : Nat} (below : position < catalog.length) :
    (catalog.createTable name table).tableAt position = catalog.tableAt position := by
  simp [Catalog.tableAt, Catalog.createTable, List.getElem?_append_left below]

/-- For every catalog, name and table, after {name}`Catalog.createTable` the position
{lean}`catalog.length` holds the new table. -/
theorem Catalog.tableAt_createTable_end (catalog : Catalog) (name : Identifier) (table : CatalogTable) :
    (catalog.createTable name table).tableAt catalog.length = some table := by
  simp [Catalog.tableAt, Catalog.createTable]

/-- For every catalog, name, table and position above the catalog length, the position
holds no table after {name}`Catalog.createTable`. -/
theorem Catalog.tableAt_createTable_above (catalog : Catalog) (name : Identifier) (table : CatalogTable)
    {position : Nat} (above : catalog.length < position) :
    (catalog.createTable name table).tableAt position = none := by
  simp [Catalog.tableAt, Catalog.createTable, List.getElem?_eq_none (by simp; omega : (catalog ++ [_]).length ≤ position)]

/-- For every database, name and table definition: if the database has one row list for each catalog
object, then after CREATE TABLE ({name}`Database.createTable`) the position at the old catalog length holds a
table with the definition and no rows. In plain words, the new table is at the end and is empty. The theorem
says nothing about a database whose row lists and catalog differ in length. Proof sketch: the catalog entry at
the end is the new table ({name}`Catalog.tableAt_createTable_end`), and the row list at that position is the
appended empty list. -/
theorem Database.table_createTable_end {database : Database} (name : Identifier) (table : CatalogTable)
    (aligned : database.rows.length = database.catalog.length) :
    (database.createTable name table).table database.catalog.length = some { shape := table, rows := [] } := by
  have empty : (database.rows ++ [[]]).getD database.catalog.length [] = [] := by
    rw [← aligned]; simp
  simp only [Database.table, Database.createTable, Catalog.tableAt_createTable_end, Option.map_some, empty]

/-- For every profile, catalog, database, name and table, assume:
* The database satisfies {name}`Conforms` with the catalog.
* The catalog from {name}`Catalog.createTable` satisfies {name}`Catalog.Valid`.
Then the database after CREATE TABLE (the new catalog, and an empty row list appended)
satisfies {name}`Conforms` with the new catalog. Proof sketch: positions below the old
length keep their entry and rows; the new position holds the table with no rows; positions
above it hold nothing. -/
theorem Conforms.createTable {catalog : Catalog} {database : Database} (name : Identifier) (table : CatalogTable)
    (conforms : Conforms profile catalog database)
    (catalogValid : (catalog.createTable name table).Valid profile.limits) :
    Conforms profile (catalog.createTable name table)
      { catalog := database.catalog.createTable name table, rows := database.rows ++ [[]] } := by
  obtain ⟨same, admitted⟩ := conforms
  subst same
  refine ⟨rfl, Database.Admitted.ofTables catalogValid (admitted.rowsShaped.append { name, entry := .table table })
    fun position => ?_⟩
  · intro result found
    rcases Nat.lt_trichotomy position database.catalog.length with below | equal | above
    · have kept : ({ catalog := database.catalog.createTable name table, rows := database.rows ++ [[]] } : Database).table
          position = database.table position := by
        simp only [Database.table, Catalog.tableAt_createTable_below _ _ _ below, rows_getD_append_nil]
      rw [kept] at found
      exact admitted.table found
    · subst equal
      simp only [Database.table, Catalog.tableAt_createTable_end, Option.map_some, Option.some.injEq,
        rows_getD_append_nil] at found
      subst found
      have empty : database.rows.getD database.catalog.length [] = [] := by
        simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by have := admitted.rowsShaped.1; omega : database.rows.length ≤ database.catalog.length)]
      exact Table.Admitted.ofEmpty empty
    · simp [Database.table, Catalog.tableAt_createTable_above _ _ _ above] at found

end Belay.Sqlite.Model
