module

public import Belay.Sqlite.Model.Mutation.Writes.LiteralData
import Belay.Sqlite.Model.Catalog.LiteralPreservationLaws
public import Belay.Sqlite.Model.Mutation.Writes.UpsertRun
public import Belay.Sqlite.Model.Mutation.Writes.RowUpdate
import all Belay.Sqlite.Model.Mutation.Writes.LiteralData
import all Belay.Sqlite.Model.Mutation.Writes.UpsertRun
import all Belay.Sqlite.Model.Mutation.Writes.RowUpdate
import Belay.Sqlite.Model.Catalog.DatabaseFactChecksLaws

public section

set_option doc.verso true

/-! The row invariant proofs need the width, storage and rowid facts supplied
by the readiness checks for INSERT, UPDATE and UPSERT. -/

namespace Belay.Sqlite.Model

/-- For every supplied row of cells and table columns: if each cell in {lit}`columns.zip values` passes
{name}`LiteralData.storedForm`, each cell is stored for the column at its position. Proof sketch: a
position with a column and a cell is a member of the zip. -/
theorem storedForm_stored {columns : List CatalogColumn} {values : List Value}
    (stored : (columns.zip values).all (fun (column, value) => LiteralData.storedForm column.affinity value) = true) :
    ∀ (position : Nat) (column : CatalogColumn) (value : Value), columns[position]? = some column →
      values[position]? = some value → Value.store column.affinity value = value := by
  intro position column value atColumn atCell
  have pair : (columns.zip values)[position]? = some (column, value) := List.getElem?_zip_eq_some.mpr ⟨atColumn, atCell⟩
  have form := List.all_eq_true.mp stored (column, value) (List.mem_of_getElem? pair)
  exact (LiteralData.storedForm_iff _ _).mp form

/-- The parts of {name}`LiteralData.insertReady` that the table atoms use. For every keys, table, supplied
rows and result table: if the check passes, then the entry of the table passes
{name}`LiteralData.aliasReady`, each supplied row has one cell for each column and is stored for the columns,
and the rowids of the result are signed 64-bit integers ({name}`Table.RowidsInRange`). Proof sketch: the
check is a conjunction of these tests. -/
theorem insertReady_parts {keys : List UniqueKey} {table result : Table} {rows : List (List Value)}
    (ready : LiteralData.insertReady keys table rows result = true) :
    LiteralData.aliasReady table.shape = true ∧
      (∀ values ∈ rows, values.length = table.shape.columns.length) ∧
      (∀ values ∈ rows, ∀ (position : Nat) (column : CatalogColumn) (value : Value),
        table.shape.columns[position]? = some column → values[position]? = some value →
          Value.store column.affinity value = value) ∧ result.RowidsInRange := by
  simp only [LiteralData.insertReady, Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at ready
  obtain ⟨⟨⟨_, alias⟩, supplied⟩, bounded⟩ := ready
  exact ⟨alias, fun values member => (supplied values member).1,
    fun values member => storedForm_stored (List.all_eq_true.mpr (supplied values member).2),
    result.rowidsInRange_of_bounded bounded⟩

/-- The parts of {name}`LiteralData.updateReady` that the table atoms use. For every keys, table,
assignments and result table: if the check passes, then the entry of the table passes
{name}`LiteralData.aliasReady`, and the rowids of the result are signed 64-bit integers. Proof sketch: the
check is a conjunction of these tests. -/
theorem updateReady_parts {keys : List UniqueKey} {table result : Table} {assignments : List (Nat × Resolved.Expr)}
    (ready : LiteralData.updateReady keys table assignments result = true) :
    LiteralData.aliasReady table.shape = true ∧ result.RowidsInRange := by
  simp only [LiteralData.updateReady, Bool.and_eq_true, List.all_eq_true] at ready
  obtain ⟨⟨⟨_, alias⟩, _⟩, bounded⟩ := ready
  exact ⟨alias, result.rowidsInRange_of_bounded bounded⟩

/-- The parts of {name}`LiteralData.upsertReady` that the table atoms use. For every keys, table, clauses,
supplied rows and reached rows: if the check passes, then the entry of the table passes
{name}`LiteralData.aliasReady`, each supplied row has one cell for each column and is stored for the columns,
and the reached rows are bounded ({name}`LiteralData.upsertBounded`). Proof sketch: the check is a
conjunction of these tests. -/
theorem upsertReady_parts {keys : List UniqueKey} {table : Table} {clauses : List Resolved.ConflictClause}
    {rows : List (List Value)} {steps : List LiteralData.UpsertStep}
    (ready : LiteralData.upsertReady keys table clauses rows steps = true) :
    LiteralData.aliasReady table.shape = true ∧
      (∀ values ∈ rows, values.length = table.shape.columns.length) ∧
      (∀ values ∈ rows, ∀ (position : Nat) (column : CatalogColumn) (value : Value),
        table.shape.columns[position]? = some column → values[position]? = some value →
          Value.store column.affinity value = value) ∧ LiteralData.upsertBounded steps = true := by
  simp only [LiteralData.upsertReady, Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at ready
  obtain ⟨⟨⟨⟨_, alias⟩, supplied⟩, _⟩, bounded⟩ := ready
  exact ⟨alias, fun values member => (supplied values member).1,
    fun values member => storedForm_stored (List.all_eq_true.mpr (supplied values member).2), bounded⟩

end Belay.Sqlite.Model
