module

public import Belay.Sqlite.Model.Mutation.Writes.LiteralDomain
public import Belay.Sqlite.Model.Mutation.Writes.RowMutation
public import Belay.Sqlite.Model.Mutation.Writes.UpsertExecution
import Belay.Sqlite.Model.Catalog.StoredCellLaws
import Belay.Sqlite.Model.Mutation.Writes.UpsertSuccessLaws
import Belay.Sqlite.Model.Query.Calm.ReadinessLaws
import all Belay.Sqlite.Model.Resolution.Write.AssignmentLaws
import Belay.Sqlite.Model.Resolution.Write.BackfillLaws
import Belay.Sqlite.Model.Values.Scalar.FunctionLaws
import all Belay.Sqlite.Model.Mutation.Writes.LiteralDomain
import all Belay.Sqlite.Model.Resolution.Write.RowWrites
import all Belay.Sqlite.Model.Mutation.Writes.RowMutation
import all Belay.Sqlite.Model.Mutation.Writes.UpsertExecution

public section

set_option doc.verso true

namespace Belay.Sqlite.Model

/-- For every valid database, no two rows of a table share a rowid
({name}`Database.RowidsDistinct`). Proof sketch: take the rowid field of the admission proof. -/
theorem Database.Valid.rowid_unique {database : Database} (valid : database.Valid profile) :
    database.RowidsDistinct :=
  valid.admitted.rowidsDistinct

/-- If {name}`fullCells` succeeds and {lean}`i < columns.length`, an omitted
column at {lean}`i` with expression default {lean}`term` gives {name}`Value.store`
with that column's affinity applied to the value of {lean}`term` in the
given context with no row input.
Proof sketch: use the omitted case of {name}`fullCells_rowWidth` and evaluate
the expression cell. -/
theorem fullCells_expression_default {columns : List CatalogColumn} {positions : List Nat}
    {written cells : List Resolved.Cell} {i : Nat} {term : Resolved.Expr} {text : String}
    (ok : fullCells columns positions written = .ok cells) (hi : i < columns.length)
    (missing : positions.idxOf? i = none)
    (expr : columns[i].defaultValue = some ⟨.expression term, text⟩)
    (ctx : Resolved.EvalContext) :
    cells[i]?.map (·.valueAt ctx columns[i].affinity) =
      some (Value.store columns[i].affinity (term.eval ctx [])) := by
  have found := ((fullCells_rowWidth _ _ _ _ ok).2 i hi).2 missing
  rw [expr] at found
  change cells[i]? = some (.expression term) at found
  rw [found]
  rfl

/-- If {name}`fullCells` succeeds and {lean}`i < columns.length`, the first
written occurrence of column {lean}`i` can supply a value, including NULL.
In that case the cell has the stored value
in every evaluation context, regardless of the default.
Proof sketch: specialize {name}`fullCells_rowWidth` to the written position. -/
theorem fullCells_explicit_value {columns : List CatalogColumn} {positions : List Nat}
    {written cells : List Resolved.Cell} {i k : Nat} {v : Value}
    (ok : fullCells columns positions written = .ok cells) (hi : i < columns.length)
    (first : positions.idxOf? i = some k) (explicit : written[k]? = some (.value v))
    (ctx : Resolved.EvalContext) :
    cells[i]?.map (·.valueAt ctx columns[i].affinity) =
      some (Value.store columns[i].affinity v) := by
  rw [((fullCells_rowWidth _ _ _ _ ok).2 i hi).1 k first, explicit]
  rfl

namespace Resolved

/-- For every evaluation context, columns and rows whose cells are all values, the rows in
the context ({name}`rowsAt`) are those values: a script of known values reads nothing of the
context. -/
theorem rowsAt_values (context : EvalContext) (columns : List CatalogColumn) (rows : List (List Value)) :
    rowsAt context columns (rows.map (·.map Cell.value)) = rows := by
  have cells : ∀ (row : List Value),
      (row.map Cell.value).zipIdx.map (fun (cell, index) =>
        cell.valueAt context ((columns[index]?.map CatalogColumn.affinity).getD .blob)) = row := by
    intro row
    apply List.ext_getElem (by simp)
    intro index _ _
    simp [Cell.valueAt]
  simp only [rowsAt, List.map_map]
  conv => rhs; rw [← List.map_id rows]
  exact List.map_congr_left fun row _ => cells row

/-- Cell evaluation preserves the number of inserted rows.
Proof sketch: the evaluator maps each row once. -/
theorem rowsAt_length (context : EvalContext) (columns : List CatalogColumn) (rows : List (List Cell)) :
    (rowsAt context columns rows).length = rows.length := by simp [rowsAt]

end Resolved

/-- The facts that the rows of an INSERT must have for the statement to succeed, for a list of keys, the
target table and the full rows to write. In plain words, the conditions are of three kinds:
* on the rows to write alone: no row has a rowid alias cell that is neither NULL nor an integer
  ({name}`LiteralData.aliasMismatch`), and every row has one cell for each column and every cell is in stored
  form ({name}`LiteralData.storedForm`);
* on the shape of the table alone: the rowid alias, if any, is an integer column
  ({name}`LiteralData.aliasReady`);
* on the table after appending the rows one after the other ({name}`LiteralData.inserted`), so also against
  the rows that the table has: the rows meet NOT NULL ({name}`LiteralData.notNullRows`), the types of a STRICT
  table ({name}`LiteralData.typedRows`), every CHECK constraint ({name}`LiteralData.checkedRows`) and every
  unique key ({name}`LiteralData.keysUnique`), the rowids are distinct ({name}`LiteralData.rowidsDistinct`),
  and they are signed 64-bit integers ({name}`LiteralData.boundedInteger`).
The structure requires nothing of the existing rows beyond what the final table needs. -/
structure InsertFits (keys : List UniqueKey) (table : Table) (values : List (List Value)) : Prop where
  /-- No row has an alias cell that SQLite refuses. -/
  aliasFree : ∀ row ∈ values, LiteralData.aliasMismatch table.shape row = false
  /-- The rowid alias is an integer column, if the table has one. -/
  aliasInteger : LiteralData.aliasReady table.shape = true
  /-- Every row has one stored cell for each column. -/
  stored : values.all (fun row => row.length == table.shape.columns.length &&
    (table.shape.columns.zip row).all fun (column, value) => LiteralData.storedForm column.affinity value) = true
  /-- The table with the rows has no NULL in a NOT NULL column. -/
  notNull : LiteralData.notNullRows (LiteralData.inserted table values) = true
  /-- The table with the rows has only cells that fit the STRICT types. -/
  typed : LiteralData.typedRows (LiteralData.inserted table values) = true
  /-- The table with the rows meets every CHECK constraint. -/
  checked : LiteralData.checkedRows (LiteralData.inserted table values) = true
  /-- The table with the rows has no two rows that conflict on a key. -/
  keysDistinct : LiteralData.keysUnique keys (LiteralData.inserted table values) = true
  /-- The table with the rows has distinct rowids. -/
  rowidsDistinct : LiteralData.rowidsDistinct (LiteralData.inserted table values) = true
  /-- The rowids of the table with the rows are signed 64-bit integers. -/
  rowidsBounded : (LiteralData.inserted table values).rows.all (fun row => LiteralData.boundedInteger row.rowid) = true

/-- The table after a fitting insert passes all four constraint checks.
Proof sketch: combine the four checks recorded by the insert condition. -/
theorem InsertFits.constraints {keys : List UniqueKey} {table : Table} {values : List (List Value)}
    (fits : InsertFits keys table values) :
    LiteralData.constraints keys (LiteralData.inserted table values) = true := by
  simp [LiteralData.constraints, fits.notNull, fits.typed, fits.checked, fits.keysDistinct]

/-- For every keys, table and rows that satisfy {name}`InsertFits`: the readiness check of the table and the values
({name}`LiteralData.insertReady`) passes. In plain words, rows that fit the table pass this one check; the step of an
INSERT also checks its subqueries and its cells. Proof sketch: every prefix of the inserted rows satisfies the constraints
({name}`LiteralData.constraints_of_appended`), and the other parts of the check are fields of {name}`InsertFits`. -/
theorem insertReady_of_fits {keys : List UniqueKey} {table : Table} {values : List (List Value)}
    (fits : InsertFits keys table values) :
    LiteralData.insertReady keys table values (LiteralData.inserted table values) = true := by
  have passes : LiteralData.constraints keys (LiteralData.inserted table values) = true := by
    simp [LiteralData.constraints, fits.notNull, fits.typed, fits.checked, fits.keysDistinct]
  obtain ⟨added, appended⟩ := LiteralData.inserted_rows_prefix table values
  have before := LiteralData.constraints_of_appended (LiteralData.shape_inserted table values) appended passes
  simp [LiteralData.insertReady, LiteralData.tableReady, before, fits.aliasInteger, fits.stored, fits.rowidsBounded]

/-- For every context and rows of known values ({name}`Resolved.Cell.value`), the rows are ready
({name}`Resolved.cellsReady`): a known value is no expression that may fail. -/
theorem cellsReady_values (context : Resolved.EvalContext) (rows : List (List Value)) :
    Resolved.cellsReady context (rows.map (·.map Resolved.Cell.value)) = true := by
  have none : (rows.map (·.map Resolved.Cell.value)).flatten.filterMap Resolved.Cell.expression? = [] := by
    rw [List.filterMap_eq_nil_iff]
    intro cell member
    simp only [List.mem_flatten, List.mem_map] at member
    obtain ⟨_, ⟨row, _, rfl⟩, found⟩ := member
    obtain ⟨value, _, rfl⟩ := List.mem_map.1 found
    exact Resolved.Cell.expression?_value value
  simp [Resolved.cellsReady, none, Resolved.anyMayFail_nil]

/-- An empty row of fixed cells passes readiness. Proof sketch: reduce the empty test. -/
theorem Resolved.cellsReady_empty (context : Resolved.EvalContext) :
    Resolved.cellsReady context [[]] = true := by
  simp [Resolved.cellsReady, Resolved.anyMayFail_nil]

namespace LiteralData

/-- For every entry and row, {name}`rowAdmitted` is {lean}`true` exactly when the rowid is valid
({name}`validRowid`), the row has as many cells as the entry has columns, the row is
{name}`Row.Stored` for the columns, and the row is {name}`Row.Aliased` for the alias of the
entry. Proof sketch: each conjunct of the check is the fact in Boolean form; the zipped pairs are
the positions that have both a column and a cell. -/
theorem rowAdmitted_iff (shape : CatalogTable) (row : Row) :
    rowAdmitted shape row = true ↔ validRowid row.rowid ∧ row.values.length = shape.columns.length ∧
      row.Stored shape.columns ∧ row.Aliased shape.rowidAlias := by
  have stored : ((shape.columns.zip row.values).all fun (column, value) => storedForm column.affinity value) = true ↔
      row.Stored shape.columns :=
    ⟨Row.Stored.of_storedForm, Row.Stored.storedForm⟩
  have aliased : (shape.rowidAlias.all fun position => row.values[position]? == some (.integer row.rowid)) = true ↔
      row.Aliased shape.rowidAlias := by
    simp only [Row.Aliased_iff]
    cases shape.rowidAlias <;> simp
  simp only [rowAdmitted, Bool.and_eq_true, beq_iff_eq, stored, aliased, boundedInteger_iff, validRowid_iff]
  simp only [and_assoc]

end LiteralData

/-! The row invariant proofs need the width, storage and rowid facts supplied
by the readiness checks for INSERT, UPDATE and UPSERT. -/

/-- For every supplied row of cells and table columns: if each cell in {lit}`columns.zip values` passes
{name}`LiteralData.storedForm`, each cell satisfies {name}`Value.Stored` for its column. Positions
without a column or cell impose nothing. Proof sketch: each position where both exist gives
a member of the zip. -/
theorem storedForm_stored {columns : List CatalogColumn} {values : List Value}
    (stored : (columns.zip values).all (fun (column, value) => LiteralData.storedForm column.affinity value) = true) :
    ∀ (position : Nat) (column : CatalogColumn) (value : Value), columns[position]? = some column →
      values[position]? = some value → Value.Stored column.affinity value := by
  intro position column value atColumn atCell
  have pair : (columns.zip values)[position]? = some (column, value) := List.getElem?_zip_eq_some.mpr ⟨atColumn, atCell⟩
  have form := List.all_eq_true.mp stored (column, value) (List.mem_of_getElem? pair)
  exact (LiteralData.storedForm_iff _ _).mp form

/-- The parts of {name}`LiteralData.insertReady` that the table atoms use. For every keys, table, supplied
rows and result table: if the check passes, then the entry of the table passes
{name}`LiteralData.aliasReady`, each supplied row has one cell for each column, each cell satisfies
{name}`Value.Stored` for its column,
and the rowids of the result are signed 64-bit integers ({name}`Table.RowidsInRange`). Proof sketch: the
check is a conjunction of these tests. -/
theorem insertReady_parts {keys : List UniqueKey} {table result : Table} {rows : List (List Value)}
    (ready : LiteralData.insertReady keys table rows result = true) :
    LiteralData.aliasReady table.shape = true ∧
      (∀ values ∈ rows, values.length = table.shape.columns.length) ∧
      (∀ values ∈ rows, ∀ (position : Nat) (column : CatalogColumn) (value : Value),
        table.shape.columns[position]? = some column → values[position]? = some value →
          Value.Stored column.affinity value) ∧ result.RowidsInRange := by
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
{name}`LiteralData.aliasReady`, each supplied row has one cell for each column, each cell satisfies
{name}`Value.Stored` for its column,
and the reached rows are bounded ({name}`LiteralData.upsertBounded`). Proof sketch: the check is a
conjunction of these tests. -/
theorem upsertReady_parts {keys : List UniqueKey} {table : Table} {clauses : List Resolved.ConflictClause}
    {rows : List (List Value)} {steps : List LiteralData.UpsertStep}
    (ready : LiteralData.upsertReady keys table clauses rows steps = true) :
    LiteralData.aliasReady table.shape = true ∧
      (∀ values ∈ rows, values.length = table.shape.columns.length) ∧
      (∀ values ∈ rows, ∀ (position : Nat) (column : CatalogColumn) (value : Value),
        table.shape.columns[position]? = some column → values[position]? = some value →
          Value.Stored column.affinity value) ∧ LiteralData.upsertBounded steps = true := by
  simp only [LiteralData.upsertReady, Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at ready
  obtain ⟨⟨⟨⟨_, alias⟩, supplied⟩, _⟩, bounded⟩ := ready
  exact ⟨alias, fun values member => (supplied values member).1,
    fun values member => storedForm_stored (List.all_eq_true.mpr (supplied values member).2), bounded⟩

end Belay.Sqlite.Model
