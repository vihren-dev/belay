module

public import Belay.Sqlite.Model.Mutation.Ddl.AddColumnConditionsLaws
public import Belay.Sqlite.Model.Mutation.Ddl.AddColumn
public import Belay.Sqlite.Model.Mutation.Writes.DatabaseConstraints
import all Belay.Sqlite.Model.Mutation.Ddl.AddColumnConditionsLaws
import all Belay.Sqlite.Model.Mutation.Ddl.AddColumn
import all Belay.Sqlite.Model.Mutation.Writes.DatabaseConstraints
import Belay.Sqlite.Model.Mutation.Ddl.AddColumnLaws
import Belay.Sqlite.Model.Resolution.Ddl.AddColumnPlainLaws
import Belay.Sqlite.Model.Resolution.Ddl.ReadDefaultLaws
import Belay.Sqlite.Model.Catalog.CatalogLaws
import Belay.Sqlite.Model.Catalog.DatabaseLaws
import Belay.Sqlite.Model.Catalog.DatabaseFactsLaws
import Belay.Sqlite.Model.Expressions.ExprAppendLaws
import Belay.Sqlite.Model.Query.Calm.RowCheckLaws

public section

set_option doc.verso true

/-! ADD COLUMN preserves NOT NULL, strict storage and CHECK constraints under their respective conditions. -/

namespace Belay.Sqlite.Model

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
