module

public import Belay.Sqlite.Model.Catalog.TableMutationLaws
public import Belay.Sqlite.Model.Mutation.Ddl.CatalogOutline
public import Belay.Sqlite.Model.Mutation.Ddl.DropColumnCellLaws
public import Belay.Sqlite.Model.Resolution.Ddl.ColumnDropShapeLaws
import Belay.Sqlite.Model.Catalog.StoredCellLaws
import Belay.Sqlite.Model.Catalog.TableMutationLaws

public section

set_option doc.verso true

/-! Shared table frame evidence and database update facts, below invariant instances. -/

namespace Belay.Sqlite.Model

/-- The shared frame contract of a table property. For each table, the following facts hold:
* a table without rows has it (CREATE TABLE stores such a table);
* a table with the same catalog entry as a table that has it, and a sublist of its rows, has it
  (DELETE stores such a table);
* a table with the same rows as a table that has it, and a shape that differs only in names
  ({lit}`CatalogTable.blankNames`), has it (a rename stores such a table);
* a table that has it and can lose a column cleanly still has it without the column (DROP COLUMN stores such a table).

Use {lit}`Table.rowidsDistinctAtom` for distinct rowids. Row-local constraint evidence extends this contract. -/
structure TableAtom (atom : Table → Prop) : Prop where
  /-- A table without rows has the property. -/
  empty : ∀ table, table.rows = [] → atom table
  /-- A table with the same entry and a sublist of the rows of a table that has the property has
  it. -/
  sublist : ∀ table other, atom table → other.shape = table.shape → other.rows.Sublist table.rows → atom other
  /-- A table with the same rows and a shape with the same names blanked
  ({lit}`CatalogTable.blankNames`) as a table that has the property has it. -/
  renamed : ∀ table other, atom table → other.rows = table.rows →
    table.shape.blankNames = other.shape.blankNames → atom other
  /-- A table that can lose a column ({lit}`CatalogTable.DropsCleanly`) and has the property still has it after
  the drop ({lit}`Table.dropColumn`): a DROP COLUMN stores such a table. -/
  dropped : ∀ table index, atom table → table.shape.DropsCleanly index → atom (table.dropColumn index)

/-- For every atom, database and object whose row lists match its catalog: if the atom is a
{name}`TableAtom` and every table of the database has it, every table of the database with the
object and an empty row list appended has it. Proof sketch: a table of the new database is a table
of the old one or has no rows ({name}`Database.table_append_cases`). -/
theorem Database.EachTable.appendEmpty {atom : Table → Prop} (tableAtom : TableAtom atom) {database : Database}
    (every : database.EachTable atom) (aligned : database.rows.length = database.catalog.length)
    (object : CatalogObject) :
    ({ catalog := database.catalog ++ [object], rows := database.rows ++ [[]] } : Database).EachTable atom := by
  apply (Database.EveryTable_iff _ _).mpr
  intro position table present
  rcases Database.table_append_cases aligned object present with old | empty
  · exact (Database.EveryTable_iff _ _).mp every position table old
  · exact tableAtom.empty table empty

end Belay.Sqlite.Model
