module

public import Belay.Sqlite.Model.Mutation.Ddl.AddColumn
public import Belay.Sqlite.Model.Catalog.DatabaseFacts
import all Belay.Sqlite.Model.Mutation.Ddl.AddColumn
import Belay.Sqlite.Model.Mutation.Ddl.AddColumnLaws
import Belay.Sqlite.Model.Catalog.CreateTableLaws
import Belay.Sqlite.Model.Catalog.DatabaseFactsLaws
import Belay.Sqlite.Model.Catalog.DatabaseLaws
import Belay.Sqlite.Model.Values.Scalar.StoreValueLaws

public section

set_option doc.verso true

/-! What ADD COLUMN keeps of each table atom of {lit}`Database.Admitted` (ADR 0022, D3, slice 4),
one law for each atom. {lit}`Table.appendColumns` keeps the old cells and the rowids, and appends
one stored cell for each new column to every row. So "rowids distinct", "rowids in range", "rows
wide" and "rows aliased" are kept without a condition, and "rows stored" is kept when the rows are
wide, because the stored form of an old cell is read at the position of its own column. -/

namespace Belay.Sqlite.Model

/-- For every table and list of columns with values: if the table satisfies {name}`Table.RowidsDistinct`,
the table after {name}`Table.appendColumns` does. Proof sketch: the rowids of the rows are the same
list. -/
theorem Table.RowidsDistinct.appendColumns {table : Table} (distinct : table.RowidsDistinct)
    (columns : List (CatalogColumn × Value)) : (table.appendColumns columns).RowidsDistinct := by
  rw [Table.rowidsDistinct_iff_nodup] at distinct ⊢
  simpa [Table.appendColumns, Row.appendValues_eq, List.map_map, Function.comp_def] using distinct

/-- For every table and list of columns with values: if the table satisfies {name}`Table.RowidsInRange`,
the table after {name}`Table.appendColumns` does. Proof sketch: a row after is an old row with cells
appended, and the rowid stays. -/
theorem Table.RowidsInRange.appendColumns {table : Table} (inRange : table.RowidsInRange)
    (columns : List (CatalogColumn × Value)) : (table.appendColumns columns).RowidsInRange := by
  rw [Table.rowidsInRange_iff_forall] at inRange ⊢
  intro row member
  obtain ⟨original, oldMember, rfl⟩ := List.mem_map.mp member
  simpa only [Row.appendValues_eq] using inRange original oldMember

/-- For every table and list of columns with values: if the table satisfies {name}`Table.RowsWide`,
the table after {name}`Table.appendColumns` does. Proof sketch: a row after has as many cells more as
the table has columns more. -/
theorem Table.RowsWide.appendColumns {table : Table} (wide : table.RowsWide)
    (columns : List (CatalogColumn × Value)) : (table.appendColumns columns).RowsWide := by
  rw [Table.rowsWide_iff_forall] at wide ⊢
  intro row member
  obtain ⟨original, oldMember, rfl⟩ := List.mem_map.mp member
  simp [Row.appendValues_eq, Table.appendColumns, wide original oldMember]

/-- For every table and list of columns with values: if the table satisfies {name}`Table.RowsWide`
and {name}`Table.RowsStored`, the table after {name}`Table.appendColumns` satisfies
{name}`Table.RowsStored`. Without {name}`Table.RowsWide` the claim is not made. Proof sketch: an
old position reads the old column and the old cell, which are stored; a new position reads the
new column and its value stored with its own affinity ({name}`Value.store_store`). -/
theorem Table.RowsStored.appendColumns {table : Table} (wide : table.RowsWide) (stored : table.RowsStored)
    (columns : List (CatalogColumn × Value)) : (table.appendColumns columns).RowsStored := by
  rw [Table.RowsStored_iff_forall] at stored ⊢
  simp only [Row.Stored_iff] at stored ⊢
  intro row member position column value columnAt cellAt
  obtain ⟨original, oldMember, rfl⟩ := List.mem_map.mp member
  have width := wide.length_eq oldMember
  simp only [Table.appendColumns, Row.appendValues_eq] at columnAt cellAt
  by_cases old : position < original.values.length
  · rw [List.getElem?_append_left old] at cellAt
    rw [List.getElem?_append_left (width ▸ old)] at columnAt
    exact stored original oldMember position column value columnAt cellAt
  · rw [List.getElem?_append_right (by omega)] at cellAt
    rw [List.getElem?_append_right (by omega)] at columnAt
    rw [← width] at columnAt
    cases found : columns[position - original.values.length]? with
    | none => simp [List.getElem?_map, found] at cellAt
    | some pair =>
      simp [List.getElem?_map, found] at columnAt cellAt
      subst column
      subst value
      exact Value.store_store _ _

/-- For every table and list of columns with values: if the table satisfies {name}`Table.RowsAliased`,
the table after {name}`Table.appendColumns` does. Proof sketch: the alias cell is an old cell, and
appending keeps the cells below the old width. -/
theorem Table.RowsAliased.appendColumns {table : Table} (aliased : table.RowsAliased)
    (columns : List (CatalogColumn × Value)) : (table.appendColumns columns).RowsAliased := by
  rw [Table.RowsAliased_iff_forall] at aliased ⊢
  simp only [Row.Aliased_iff] at aliased ⊢
  intro row member position alias
  obtain ⟨original, oldMember, rfl⟩ := List.mem_map.mp member
  have cell := aliased original oldMember position alias
  have old : position < original.values.length := (List.getElem?_eq_some_iff.mp cell).1
  simpa [Table.appendColumns, Row.appendValues_eq, List.getElem?_append_left old] using cell

/-- For every admitted table and list of column/value pairs, {name}`Table.appendColumns`
gives an admitted table ({name}`Table.Admitted`). With no rows, each fact is vacuous. Column
support is a separate catalog check. Proof sketch: one law for each fact
({name}`Table.RowidsDistinct.appendColumns`, {name}`Table.RowidsInRange.appendColumns`,
{name}`Table.RowsWide.appendColumns`, {name}`Table.RowsStored.appendColumns`,
{name}`Table.RowsAliased.appendColumns`). -/
theorem Table.Admitted.appendColumns {table : Table} {columns : List (CatalogColumn × Value)}
    (admitted : table.Admitted) : (table.appendColumns columns).Admitted :=
  ⟨admitted.rowidsDistinct.appendColumns columns, admitted.rowidsInRange.appendColumns columns,
    admitted.rowsWide.appendColumns columns, admitted.rowsStored.appendColumns admitted.rowsWide columns,
    admitted.rowsAliased.appendColumns columns⟩

/-- For every profile, catalog, database, table, position, column and value, assume:
* The original database satisfies {name}`Conforms` with the original catalog.
* The view has the given table at the selected position.
* The catalog from {name}`Catalog.addColumn` satisfies {name}`Catalog.Valid`.
Then {name}`Database.addColumn` satisfies {name}`Conforms` with the extended catalog. A
position without a table cannot satisfy the second assumption. Use this theorem after
checking the new catalog. Proof sketch: the changed table is the old valid table with the
column appended ({name}`Database.table_addColumn`, {name}`Table.Admitted.appendColumns`);
every other position is unchanged ({name}`Database.table_addColumn_other`). -/
theorem Conforms.addColumn {catalog : Catalog} {database : Database} {table : Table} {column : CatalogColumn}
    (value : Value) (conforms : Conforms profile catalog database) (present : database.table position = some table)
    (catalogValid : (catalog.addColumn position column).Valid profile.limits) :
    Conforms profile (catalog.addColumn position column) (database.addColumn position column value) := by
  rw [Conforms_iff] at conforms ⊢
  obtain ⟨same, admitted⟩ := conforms
  subst same
  refine ⟨rfl, Database.Admitted.ofTables catalogValid (admitted.rowsShaped.addColumn present column value) ?_⟩
  · apply (Database.EveryTable_iff _ _).mpr
    intro other result found
    by_cases equal : other = position
    · subst other
      rw [Database.table_addColumn column value present] at found
      cases found
      exact (admitted.table present).appendColumns
    · rw [Database.table_addColumn_other database column value equal] at found
      exact admitted.table found
end Belay.Sqlite.Model
