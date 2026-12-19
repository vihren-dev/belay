module

public import Belay.Sqlite.Model.Mutation.Writes.DatabaseConstraints
import Belay.Sqlite.Model.Query.Calm.IntegrityCheckLaws
public import Belay.Sqlite.Model.Mutation.Writes.LiteralData
import all Belay.Sqlite.Model.Mutation.Writes.LiteralData
import Belay.Sqlite.Model.Query.Eval.QueryRulesLaws
import Belay.Sqlite.Model.Mutation.Writes.ConstraintCheckLaws

public section

set_option doc.verso true

/-! The write constraints characterized by an integrity check of all cells. -/

namespace Belay.Sqlite.Model

/-- For every table name, table and row: the row has no failure of its cells
({name}`Table.cellFailures`) exactly when, in the pairs of a column and a cell, no NOT NULL
column holds NULL, the row fits the types ({name}`LiteralData.typesFit`) and it satisfies the
CHECK constraints ({name}`LiteralData.checksHold`).
Proof sketch: apply {name}`Table.cellFailures_iff_checks`, whose type check is the
definition of {name}`LiteralData.typesFit`. -/
theorem Table.cellFailures_eq_nil (name : Identifier) (table : Table) (row : Row) :
    table.cellFailures name row = [] ↔
      ((table.shape.columns.zip row.values).all fun (column, value) => !column.notNull || value != .null) = true ∧
        LiteralData.typesFit table.shape row = true ∧ LiteralData.checksHold table.shape row = true := by
  exact Table.cellFailures_iff_checks name table row

/-- For every table name and table: no row of the table in scan order has a failure of its
cells exactly when the table satisfies {name}`Table.NotNull`, {name}`Table.TypesFit` and
{name}`Table.ChecksHold`. Proof sketch: the scan is a permutation of the rows
({name}`Table.scanRows_perm`), and each fact is the check of {name}`Table.cellFailures_eq_nil`
over every row ({name}`Table.notNullRows_iff` and the others). -/
theorem Table.cellFailures_scan (name : Identifier) (table : Table) :
    (∀ row ∈ table.scanRows, table.cellFailures name row = []) ↔ table.NotNull ∧ table.TypesFit ∧ table.ChecksHold := by
  rw [← Table.notNullRows_iff, ← Table.typedRows_iff, ← Table.checkedRows_iff]
  simp only [LiteralData.notNullRows, LiteralData.typedRows, LiteralData.checkedRows, List.all_eq_true,
    table.scanRows_perm.mem_iff, Table.cellFailures_eq_nil]
  exact ⟨fun all => ⟨fun row member => (all row member).1, fun row member => (all row member).2.1,
      fun row member => (all row member).2.2⟩,
    fun ⟨nulls, types, checks⟩ row member => ⟨nulls row member, types row member, checks row member⟩⟩

end Belay.Sqlite.Model
