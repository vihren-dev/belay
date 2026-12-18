module

public import Belay.Sqlite.Model.Mutation.Ddl.AddColumn
import all Belay.Sqlite.Model.Mutation.Ddl.AddColumn
import Belay.Sqlite.Model.Catalog.TableChangesLaws
import Belay.Sqlite.Model.Catalog.DatabaseLaws

public section

set_option doc.verso true

namespace Belay.Sqlite.Model

/-- For every database, position, column and value: if the view has a table at the
position, then after {name}`Database.addColumn` the view has that table with the column
appended ({name}`Table.appendColumns`). Proof sketch: the catalog entry gets the column
({name}`Catalog.tableAt_addColumn_same`) and {lit}`List.modify` appends the stored value
to each row at the position. -/
theorem Database.table_addColumn {database : Database} {position : Nat} {table : Table}
    (column : CatalogColumn) (value : Value) (present : database.table position = some table) :
    (database.addColumn position column value).table position = some (table.appendColumns [(column, value)]) := by
  rw [Database.table_eq] at present ⊢
  cases h : database.catalog.tableAt position with
  | none => simp [h] at present
  | some old =>
    simp only [h, Option.map_some, Option.some.injEq] at present
    subst present
    simp only [Database.addColumn, Catalog.tableAt_addColumn_same column h, Option.map_some, Option.some.injEq,
      Table.appendColumns, List.getD_eq_getElem?_getD, List.getElem?_modify]
    cases database.rows[position]? <;> simp

/-- For every database, two distinct positions, column and value,
{name}`Database.addColumn` at one position leaves the view at the other position
unchanged. Proof sketch: the catalog entry and the row list at the other position are
unchanged by {lit}`List.set` and {lit}`List.modify`. -/
theorem Database.table_addColumn_other (database : Database) {position other : Nat} (column : CatalogColumn)
    (value : Value) (distinct : other ≠ position) :
    (database.addColumn position column value).table other = database.table other := by
  simp [Database.table_eq, Database.addColumn, Catalog.tableAt_addColumn_other _ column distinct,
    List.getD_eq_getElem?_getD, Ne.symm distinct]

/-- For every table, appending no columns gives the same table, including its
rows and keys. The proof unfolds the table and row operations. -/
theorem Table.appendColumns_nil (table : Table) : table.appendColumns [] = table := by
  cases table
  simp [Table.appendColumns, Row.appendValues_eq]

/-- For every table and two column/value lists, consecutive extensions equal one
extension by their concatenation. The proof distributes row mapping over append. -/
theorem Table.appendColumns_append (table : Table) (first second : List (CatalogColumn × Value)) :
    (table.appendColumns first).appendColumns second = table.appendColumns (first ++ second) := by
  simp [Table.appendColumns, Row.appendValues_eq, List.map_map,
    List.append_assoc, Function.comp_def]

end Belay.Sqlite.Model
