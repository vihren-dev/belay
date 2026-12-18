module

public import Belay.Sqlite.Model.Catalog.KeyReadLaws
public import Belay.Sqlite.Model.Mutation.Ddl.AddColumnLaws
public import Belay.Sqlite.Model.Mutation.Ddl.CatalogChanges
public import Belay.Sqlite.Model.Mutation.Writes.LiteralDomain
import Belay.Sqlite.Model.Catalog.CatalogLookupLaws
import Belay.Sqlite.Model.Catalog.StoredCellLaws
import Belay.Sqlite.Model.Expressions.ContextLaws
import Belay.Sqlite.Model.Mutation.Writes.ConstraintCheckLaws
import Belay.Sqlite.Model.Query.Calm.ParentLookupLaws
import Belay.Sqlite.Model.Resolution.Ddl.AddColumnLaws
import all Belay.Sqlite.Model.Mutation.Ddl.AddColumnLaws
import all Belay.Sqlite.Model.Mutation.Ddl.CatalogChanges
import all Belay.Sqlite.Model.Mutation.Writes.LiteralDomain

public section

set_option doc.verso true

/-! The declared constraints of a table with a column appended, with any cell in each row
({lit}`Table.appendCells`). The new column has no NOT NULL, no STRICT type and no CHECK, and the old checks
and keys read only old columns, so the cell that each row gets changes no constraint: the table with the
column keeps every constraint that the old table has. ADD COLUMN gives such a table with NULL cells, and
the backfill UPDATE of a derived-column migration gives one with the derived cells
({lit}`Table.addDerivedColumn`), so the write check of the backfill passes. -/

namespace Belay.Sqlite.Model

/-- The table with the column appended to its shape and the cell of the function appended to each row.
Rowids and row order stay. For example, {lit}`Table.addDerivedColumn` appends the stored value of an
expression over the row. -/
def Table.appendCells (table : Table) (column : CatalogColumn) (cell : Row → Value) : Table :=
  { shape := { table.shape with columns := table.shape.columns ++ [column] },
    rows := table.rows.map fun row => row.appendValues [cell row] }

/-- For every table with wide rows, column, cell function, row of the table with the cells appended, and
position at which the appended shape has a column and the row has a cell: there is an old row of the table
such that the row is the old row with one value appended, and one of these holds:

* the old shape has the same column at the position, and the old row has the same cell there;
* the column at the position is the appended column.

Proof sketch: split the appended lists at the width. -/
theorem Table.appendCells_cases {table : Table} (wide : table.RowsWide) {column : CatalogColumn}
    {cell : Row → Value} {row : Row} (member : row ∈ (table.appendCells column cell).rows)
    {position : Nat} {atColumn : CatalogColumn} {atValue : Value}
    (hasColumn : (table.appendCells column cell).shape.columns[position]? = some atColumn)
    (hasValue : row.values[position]? = some atValue) :
    ∃ old ∈ table.rows, (∃ extra, row = old.appendValues [extra]) ∧
      ((table.shape.columns[position]? = some atColumn ∧ old.values[position]? = some atValue) ∨
        atColumn = column) := by
  simp only [Table.appendCells, List.mem_map] at member hasColumn
  obtain ⟨old, inOld, rfl⟩ := member
  refine ⟨old, inOld, ⟨_, rfl⟩, ?_⟩
  have width := (Table.rowsWide_iff_forall _).mp wide old inOld
  simp only [Row.appendValues_eq] at hasValue
  by_cases below : position < table.shape.columns.length
  · rw [List.getElem?_append_left below] at hasColumn
    rw [List.getElem?_append_left (width ▸ below)] at hasValue
    exact .inl ⟨hasColumn, hasValue⟩
  · rw [List.getElem?_append_right (Nat.le_of_not_lt below)] at hasColumn
    cases rest : position - table.shape.columns.length with
    | zero => simp_all
    | succ _ => simp_all

/-- For every table, column without NOT NULL, STRICT type and CHECK, cell function and keys: if the rows
of the table are wide, the table satisfies {name}`Table.NotNull`, {name}`Table.TypesFit`,
{name}`Table.ChecksHold` and {name}`Table.KeysUnique` for the keys, each of its CHECK constraints and each
key reads only columns below its width, and its rowids are distinct, then the table with the cells
appended ({name}`Table.appendCells`) passes the write check: {name}`LiteralData.constraints` for the keys
and {name}`LiteralData.rowidsDistinct`. The cell function is arbitrary, so the cell of the new column can
be any value. Proof sketch: an old position has the old column and the old cell
({name}`Table.appendCells_cases`), and the new column requires nothing of its cell; an old CHECK
and an old key ignore the appended cell ({name}`Resolved.Expr.eval_append`,
{name}`LiteralData.keyEqual_append`); the rowids are those of the table. -/
theorem Table.appendCells_checked {table : Table} {column : CatalogColumn} {cell : Row → Value}
    {keys : List UniqueKey} (wide : table.RowsWide) (notNull : table.NotNull) (fits : table.TypesFit)
    (holds : table.ChecksHold) (unique : table.KeysUnique keys) (distinct : table.RowidsDistinct)
    (checksBelow : ∀ check ∈ table.shape.allChecks, check.condition.readsBelow table.shape.columns.length = true)
    (keysBelow : ∀ key ∈ keys, key.readsBelow table.shape.columns.length = true)
    (nullable : column.notNull = false) (loose : column.strictType = none) (unchecked : column.checks = []) :
    LiteralData.constraints keys (table.appendCells column cell) = true ∧
      LiteralData.rowidsDistinct (table.appendCells column cell) = true := by
  have widths := (Table.rowsWide_iff_forall _).mp wide
  rw [Table.NotNull_iff_forall] at notNull
  rw [Table.TypesFit_iff_forall] at fits
  refine ⟨(Table.constraints_iff _ _).mpr ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · rw [Table.NotNull_iff_forall]
    intro row member position atColumn atValue hasColumn hasValue required
    obtain ⟨old, inOld, -, cases⟩ := Table.appendCells_cases wide member hasColumn hasValue
    rcases cases with ⟨oldColumn, oldCell⟩ | rfl
    · exact notNull old inOld position atColumn atValue oldColumn oldCell required
    · rw [nullable] at required; cases required
  · rw [Table.TypesFit_iff_forall]
    intro row member position atColumn atValue hasColumn hasValue
    obtain ⟨old, inOld, -, cases⟩ := Table.appendCells_cases wide member hasColumn hasValue
    rcases cases with ⟨oldColumn, oldCell⟩ | rfl
    · exact fits old inOld position atColumn atValue oldColumn oldCell
    · rw [loose]; rfl
  · intro row member check inChecks
    simp only [Table.appendCells, List.mem_map] at member
    obtain ⟨old, inOld, rfl⟩ := member
    have oldCheck : check ∈ table.shape.allChecks := by
      simpa [Table.appendCells, CatalogTable.allChecks_eq, List.flatMap_append, unchecked] using inChecks
    have same := Resolved.Expr.eval_append (.plain 0) (Resolved.EvalContext.plain_rowFree 0) old.values
      [cell old] (Nat.le_of_eq (widths old inOld).symm)
      (checksBelow check oldCheck)
    simpa [LiteralData.checkHolds_eq, Row.appendValues_eq, same] using holds old inOld check oldCheck
  · intro key member
    simp only [Table.appendCells]
    rw [List.pairwise_map]
    refine (unique key member).imp_of_mem fun {first second} atFirst atSecond conflictFree => ?_
    rw [LiteralData.keyEqual_append (Nat.le_of_eq (widths first atFirst).symm) (Nat.le_of_eq (widths second atSecond).symm)
      _ _ (keysBelow key member)]
    exact conflictFree
  · rw [Table.rowidsDistinct_iff, Table.rowidsDistinct_iff_nodup]
    simpa [Table.appendCells, List.map_map, Function.comp_def, Row.appendValues_eq] using
      (Table.rowidsDistinct_iff_nodup _).mp distinct

/-! ADD COLUMN preserves NOT NULL, strict storage and CHECK constraints under their respective conditions. -/

/-- For every table, column and value: if the table satisfies {name}`Table.NotNull`, its rows are
wide, and the value is an added cell ({name}`AddedCell`), the table with the column appended
satisfies {name}`Table.NotNull`. Proof sketch: an old position has the old column and the old
cell ({name}`Table.appendColumns_cases`); the new position holds the stored default, which is the
default ({name}`readDefaultValue_stored`), and it is not NULL when the column is NOT NULL. -/
theorem Table.NotNull.appendColumn {table : Table} (notNull : table.NotNull) (wide : table.RowsWide)
    {column : CatalogColumn} {value : Value} (added : AddedCell table column value) :
    (table.appendColumns [(column, value)]).NotNull := by
  rw [Table.NotNull_iff_forall] at notNull ⊢
  intro row member position atColumn atValue hasColumn hasValue flagged
  obtain ⟨old, inOld, rfl, cases⟩ := Table.appendColumns_cases wide member hasColumn hasValue
  rcases cases with ⟨oldColumn, oldCell⟩ | ⟨rfl, rfl⟩
  · exact notNull old inOld position atColumn atValue oldColumn oldCell flagged
  · rcases added with empty | ⟨read, nullOk, _⟩
    · simp [empty] at inOld
    · rw [readDefaultValue_stored _ _ read]
      exact nullOk flagged

/-- For every table, column and value: if the table satisfies {name}`Table.TypesFit`, its rows are
wide, the stored default fits the strict type when the table has rows
({name}`strictDefaultFits`), and the value is an added cell ({name}`AddedCell`), the table with the
column appended satisfies {name}`Table.TypesFit`. Proof sketch: an old position is as in
{name}`Table.NotNull.appendColumn`; the new cell is the default, and
{name}`strictDefaultFits` says that it fits. -/
theorem Table.TypesFit.appendColumn {table : Table} (fits : table.TypesFit) (wide : table.RowsWide)
    {column : CatalogColumn} {value : Value} (strict : table.rows ≠ [] → strictDefaultFits column = true)
    (added : AddedCell table column value) : (table.appendColumns [(column, value)]).TypesFit := by
  rw [Table.TypesFit_iff_forall] at fits ⊢
  intro row member position atColumn atValue hasColumn hasValue
  obtain ⟨old, inOld, rfl, cases⟩ := Table.appendColumns_cases wide member hasColumn hasValue
  rcases cases with ⟨oldColumn, oldCell⟩ | ⟨rfl, rfl⟩
  · exact fits old inOld position atColumn atValue oldColumn oldCell
  · rcases added with empty | ⟨read, _, _⟩
    · simp [empty] at inOld
    · rw [readDefaultValue_stored _ _ read]
      have fitting := strict (List.ne_nil_of_mem inOld)
      exact strictDefaultFits_of_read read fitting

/-- For every table, column and value: the CHECK constraints of the table with the column
appended ({name}`CatalogTable.allChecks`) are those of the old columns, those of the new column,
and those of the table. Proof sketch: unfold the definition; the columns are appended. -/
theorem Table.allChecks_appendColumn (table : Table) (column : CatalogColumn) (value : Value) :
    (table.appendColumns [(column, value)]).shape.allChecks =
      table.shape.columns.flatMap (·.checks) ++ column.checks ++ table.shape.checks := by
  simp [Table.appendColumns, CatalogTable.allChecks_eq, List.flatMap_append]

/-- For every table, column and value: if the table satisfies {name}`Table.ChecksHold`, its rows
are wide, each of its CHECK constraints reads only columns below its width
({name}`Resolved.Expr.readsBelow`), and the value is an added cell ({name}`AddedCell`), the table
with the column appended satisfies {name}`Table.ChecksHold`. Proof sketch: a CHECK of the old table
ignores the appended cell ({name}`Resolved.Expr.eval_append`); a CHECK of the new column holds on
the row with the default appended, by the added cell, and the stored default is the default
({name}`readDefaultValue_stored`). -/
theorem Table.ChecksHold.appendColumn {table : Table} (holds : table.ChecksHold) (wide : table.RowsWide)
    (reads : ∀ check ∈ table.shape.allChecks, check.condition.readsBelow table.shape.columns.length = true)
    {column : CatalogColumn} {value : Value} (added : AddedCell table column value) :
    (table.appendColumns [(column, value)]).ChecksHold := by
  intro row member check inChecks
  simp only [Table.appendColumns, List.map_cons, List.map_nil, List.mem_map] at member
  obtain ⟨old, inOld, rfl⟩ := member
  rw [Table.allChecks_appendColumn, List.mem_append, List.mem_append] at inChecks
  rcases inChecks with (oldColumns | newColumn) | tableCheck
  · have oldCheck : check ∈ table.shape.allChecks := by
      rw [CatalogTable.allChecks_eq]
      exact List.mem_append_left _ oldColumns
    have same := Resolved.Expr.eval_append (.plain 0) (Resolved.EvalContext.plain_rowFree 0) old.values
      [Value.store column.affinity value] (Nat.le_of_eq (wide.length_eq inOld).symm) (reads check oldCheck)
    simpa [LiteralData.checkHolds_eq, Row.appendValues_eq, same] using holds old inOld check oldCheck
  · rcases added with empty | ⟨read, _, newHolds⟩
    · simp [empty] at inOld
    · simpa [Row.appendValues_eq, readDefaultValue_stored column value read] using newHolds old inOld check newColumn
  · have oldCheck : check ∈ table.shape.allChecks := by
      rw [CatalogTable.allChecks_eq]
      exact List.mem_append_right _ tableCheck
    have same := Resolved.Expr.eval_append (.plain 0) (Resolved.EvalContext.plain_rowFree 0) old.values
      [Value.store column.affinity value] (Nat.le_of_eq (wide.length_eq inOld).symm) (reads check oldCheck)
    simpa [LiteralData.checkHolds_eq, Row.appendValues_eq, same] using holds old inOld check oldCheck

end Belay.Sqlite.Model
