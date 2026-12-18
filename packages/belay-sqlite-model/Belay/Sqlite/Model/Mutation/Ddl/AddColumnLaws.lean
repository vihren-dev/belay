module

public import Belay.Sqlite.Model.Mutation.Ddl.AddColumn
import all Belay.Sqlite.Model.Mutation.Ddl.AddColumn
import Belay.Sqlite.Model.Catalog.TableChangesLaws
import Belay.Sqlite.Model.Catalog.DatabaseLaws

public import Belay.Sqlite.Model.Catalog.EveryTableLaws
import Belay.Sqlite.Model.Catalog.DatabaseFactsLaws

import Belay.Sqlite.Model.Catalog.RowsShapedLaws

public section

set_option doc.verso true

/-! The statement preservation proofs use these facts about table lookup,
row shape and table properties after ADD COLUMN. -/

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

/-- For every table with wide rows, column, value, row, position, column and cell: if the row is a
row of the table with the column appended ({name}`Table.appendColumns`), and the new table has the
column and the cell at the position, the row is a row of the table with the stored default
appended, and either the old table has the same column and the old row the same cell at the
position, or the column is the new column and the cell is its stored default
({name}`Value.store` with the affinity of the column). Proof sketch: a position below the width
reads the old column and the old cell; the position of the width reads the new ones; no cell is
past it. -/
theorem Table.appendColumns_cases {table : Table} (wide : table.RowsWide) {column : CatalogColumn} {value : Value}
    {row : Row} (member : row ∈ (table.appendColumns [(column, value)]).rows) {position : Nat}
    {atColumn : CatalogColumn} {atValue : Value}
    (hasColumn : (table.appendColumns [(column, value)]).shape.columns[position]? = some atColumn)
    (hasValue : row.values[position]? = some atValue) :
    ∃ old ∈ table.rows, row = old.appendValues [Value.store column.affinity value] ∧
      ((table.shape.columns[position]? = some atColumn ∧ old.values[position]? = some atValue) ∨
        (atColumn = column ∧ atValue = Value.store column.affinity value)) := by
  simp only [Table.appendColumns, List.map_cons, List.map_nil, List.mem_map] at member hasColumn
  obtain ⟨old, inOld, rfl⟩ := member
  refine ⟨old, inOld, rfl, ?_⟩
  have width := wide.length_eq inOld
  simp only [Row.appendValues_eq] at hasValue
  by_cases below : position < table.shape.columns.length
  · rw [List.getElem?_append_left below] at hasColumn
    rw [List.getElem?_append_left (width ▸ below)] at hasValue
    exact .inl ⟨hasColumn, hasValue⟩
  · rw [List.getElem?_append_right (Nat.le_of_not_lt below)] at hasColumn
    rw [List.getElem?_append_right (width ▸ Nat.le_of_not_lt below)] at hasValue
    cases rest : position - table.shape.columns.length with
    | zero => simp_all
    | succ _ => simp_all

/-- For every atom, database, target, column and value: if every table of the database has the
atom, and the atom holds for the table at the target with the column appended
({name}`Table.appendColumns`), every table of the database after {lit}`Database.addColumn` has it.
Proof sketch: the table at the target is the old table with the column appended
({name}`Database.table_addColumn`), every other table is the same
({name}`Database.table_addColumn_other`), and a target without a table has no table after the
ADD COLUMN either. -/
theorem Database.EachTable.addColumn {atom : Table → Prop} {database : Database} (every : database.EachTable atom)
    (target : Nat) (column : CatalogColumn) (value : Value)
    (appended : ∀ table, database.table target = some table → atom (table.appendColumns [(column, value)])) :
    (database.addColumn target column value).EachTable atom := by
  apply (Database.EveryTable_iff _ _).mpr
  intro position table present
  by_cases same : position = target
  · subst same
    cases found : database.table position with
    | none =>
      exfalso
      have absent : database.catalog.tableAt position = none := by simpa [Database.table_eq] using found
      have still := Catalog.tableAt_addColumn_none column absent
      simp [Database.table_eq, Database.addColumn, still] at present
    | some old =>
      rw [Database.table_addColumn column value found, Option.some.injEq] at present
      subst present
      exact appended old found
  · rw [Database.table_addColumn_other database column value same] at present
    exact (Database.EveryTable_iff _ _).mp every position table present

/-- For every shaped database, position of a table, column and value, the database after
{name}`Database.addColumn` is shaped. Proof sketch: the catalog keeps its length
({name}`Catalog.length_addColumn`) and every entry that is not a table; the row lists keep their
length, and only the table's changes. -/
theorem Database.RowsShaped.addColumn {database : Database} (shaped : database.RowsShaped) {position : Nat}
    {table : Table} (present : database.table position = some table) (column : CatalogColumn) (value : Value) :
    (database.addColumn position column value).RowsShaped := by
  rw [Database.RowsShaped_iff] at shaped ⊢
  refine ⟨by simp [Database.addColumn, Catalog.length_addColumn, shaped.1], fun other absent => ?_⟩
  by_cases equal : other = position
  · subst other
    have kept := Database.table_addColumn column value present
    simp [Database.table_eq, absent] at kept
  · change (database.catalog.addColumn position column).tableAt other = none at absent
    rw [Catalog.tableAt_addColumn_other _ column equal] at absent
    simpa [Database.addColumn, List.getD_eq_getElem?_getD, List.getElem?_modify, Ne.symm equal] using
      shaped.2 other absent

/-- Appending a column adds one stored value to each row in its original order.
Proof sketch: reduce the singleton list in the row update. -/
theorem Table.appendColumn_rows (table : Table) (column : CatalogColumn) (value : Value) :
    (table.appendColumns [(column, value)]).rows =
      table.rows.map (·.appendValues [Value.store column.affinity value]) := by rfl

/-- The catalog after ADD COLUMN does not depend on the stored value.
Proof sketch: project the catalog field of the updated database. -/
theorem Database.addColumn_catalog (database : Database) (position : Nat) (column : CatalogColumn)
    (value : Value) : (database.addColumn position column value).catalog =
      database.catalog.addColumn position column := by rfl

/-- Appending one value extends the stored shape by its column.
Proof sketch: compute the singleton column list. -/
theorem Table.appendColumns_shape_single (table : Table) (column : CatalogColumn) (value : Value) :
    (table.appendColumns [(column, value)]).shape =
      { table.shape with columns := table.shape.columns ++ [column] } := by rfl

end Belay.Sqlite.Model
