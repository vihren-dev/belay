module

public import Belay.Sqlite.Model.Expressions.ContextLaws
public import Belay.Sqlite.Model.Mutation.Ddl.AppendConstraintLaws
public import Belay.Sqlite.Model.Mutation.Ddl.CatalogChanges
public import Belay.Sqlite.Model.Mutation.Writes.RowMutation
public import Belay.Sqlite.Model.Query.Exec
import Belay.Sqlite.Model.Catalog.StoredCellLaws
import Belay.Sqlite.Model.Mutation.Ddl.AddColumnLaws
import Belay.Sqlite.Model.Mutation.Writes.AdmittedCellLaws
import Belay.Sqlite.Model.Mutation.Writes.AdmittedRowLaws
import Belay.Sqlite.Model.Query.Calm.QueryPlainLaws
import Belay.Sqlite.Model.Query.Eval.ScanLaws
import Belay.Sqlite.Model.Values.Scalar.FunctionLaws
import all Belay.Sqlite.Model.Mutation.Ddl.AppendConstraintLaws
import all Belay.Sqlite.Model.Mutation.Ddl.CatalogChanges
import all Belay.Sqlite.Model.Mutation.Writes.LiteralDomain
import all Belay.Sqlite.Model.Mutation.Writes.RowMutation

public section

set_option doc.verso true

/-! The row effect of backfilling an appended column from an expression (ADR 0017, S6). The
migration adds a column, which holds NULL in every row, and then assigns to it a value derived from
the other cells of the same row. These laws use the existing assignment evaluator
({lit}`LiteralData.assign`). Their structural premises exclude generated-cell effects; the effect of
the whole statement and its triggers are separate laws. -/

namespace Belay.Sqlite.Model
open Resolved

/-- For every column list with no NUMERIC affinity, {name}`LiteralData.normalizeRow`
leaves every value list unchanged, including positions outside the column list.
Proof sketch: {name}`LiteralData.rewriteCell_of_other` applies at each position,
using the default affinity for a missing column. -/
theorem LiteralData.normalizeRow_of_other (columns : List CatalogColumn) (values : List Value)
    (other : ∀ c ∈ columns, c.affinity ≠ .numeric) : LiteralData.normalizeRow columns values = values := by
  apply List.ext_getElem?
  intro i
  have affinity : LiteralData.positionAffinity columns i ≠ .numeric := by
    unfold LiteralData.positionAffinity
    cases atColumn : columns[i]? with
    | none => decide
    | some column => exact other column (List.mem_of_getElem? atColumn)
  rw [LiteralData.normalizeRow, List.getElem?_mapIdx]
  cases values[i]? with
  | none => rfl
  | some value => simp only [Option.map_some, LiteralData.rewriteCell_of_other affinity]

/-- Appending a NULL column to a wide row fixed by normalization keeps the
extended row fixed. Proof sketch: old positions see the same affinity and
the last cell is NULL at any affinity. -/
private theorem normalize_append_null {columns : List CatalogColumn} {values : List Value}
    (column : CatalogColumn) (wide : values.length = columns.length)
    (stable : LiteralData.normalizeRow columns values = values) :
    LiteralData.normalizeRow (columns ++ [column]) (values ++ [.null]) = values ++ [.null] := by
  have sameCells : LiteralData.normalizeRow (columns ++ [column]) values =
      LiteralData.normalizeRow columns values := by
    apply List.ext_getElem?
    intro i
    by_cases inside : i < columns.length
    · simp [LiteralData.normalizeRow, LiteralData.positionAffinity, List.getElem?_append_left inside]
    · simp [LiteralData.normalizeRow, List.getElem?_eq_none (by omega : values.length ≤ i)]
  unfold LiteralData.normalizeRow at sameCells stable ⊢
  have keep : ∀ a, LiteralData.rewriteCell a .null = .null := by intro a; cases a <;> rfl
  simp only [List.mapIdx_concat, sameCells, stable, keep]

/-- Backfilling an appended NULL cannot stale an index through normalization
when all original rows were stable. Proof sketch: every extended row is
stable by the append law, so the final existential search fails. -/
theorem backfill_index (catalog : Catalog) (target : Nat) (table : Table) (column : CatalogColumn)
    (wide : table.RowsWide)
    (stable : ∀ row ∈ table.rows, LiteralData.normalizeRow table.shape.columns row.values = row.values) :
    LiteralData.riskyRewrite catalog target (table.appendColumns [(column, .null)]) = false := by
  have clear : (table.appendColumns [(column, .null)]).rows.any (fun row =>
      LiteralData.normalizeRow (table.appendColumns [(column, .null)]).shape.columns row.values != row.values) = false := by
    simp only [Table.appendColumns, Table.extendColumns, List.map_cons, List.map_nil, Value.store_null,
      List.any_map, List.any_eq_false, Function.comp_apply, Row.appendValues_eq]
    intro row member
    simp [normalize_append_null column ((Table.rowsWide_iff_forall _).mp wide row member) (stable row member)]
  simp [LiteralData.riskyRewrite, clear]

/-- For every context whose subqueries do not depend on the outer row, columns without a generated
column, appended column without a generated expression, row of the same width as the columns
that {name}`LiteralData.normalizeRow` preserves, and expression that reads only cells below the number of columns: assigning the appended cell to the
expression gives the row with one appended cell, which is the value of the expression stored with the
affinity of the appended column. Every old cell and the rowid stay. In plain words, the backfill of a
derived column writes {lit}`store(affinity, expression(row))` and changes nothing else. The expression can
be any expression of the old cells, so {lit}`lower` of one column, a concatenation and an integer
sum are instances. Proof sketch: normalization preserves the extended row, generated-cell
evaluation is the identity, and the expression reads the same
value over the row with the NULL cell appended ({name}`Expr.eval_append`), and the one assignment replaces
the appended NULL. -/
theorem assign_derived_append (context : EvalContext) (rowFree : context.RowFree)
    (columns : List CatalogColumn) (column : CatalogColumn) (row : Row) (derived : Expr)
    (wide : row.values.length = columns.length) (below : derived.readsBelow columns.length = true)
    (plain : ∀ old ∈ columns, old.generated = none) (newPlain : column.generated = none)
    (stable : LiteralData.normalizeRow columns row.values = row.values) :
    LiteralData.assign context (columns ++ [column]) [(columns.length, derived)] (row.appendValues [.null]) =
      row.appendValues [Value.store column.affinity (derived.eval context row.values)] := by
  have allPlain : ∀ old ∈ columns ++ [column], old.generated = none := by
    intro old member
    rcases List.mem_append.mp member with before | added
    · exact plain old before
    · rcases List.mem_singleton.mp added with rfl
      exact newPlain
  have same : derived.eval context (row.values ++ [Value.null]) = derived.eval context row.values :=
    Expr.eval_append context rowFree row.values [.null] (Nat.le_of_eq wide.symm) below
  have affinity : LiteralData.positionAffinity (columns ++ [column]) columns.length = column.affinity := by
    simp [LiteralData.positionAffinity]
  unfold LiteralData.assign LiteralData.assignFrom
  rw [LiteralData.generatedCells_plain _ _ allPlain]
  simp only [Row.appendValues_eq, List.foldl_cons, List.foldl_nil, same, affinity,
    normalize_append_null column wide stable]
  simp [← wide, List.set_append_right]

/-- For every context whose subqueries do not depend on the outer row, table with wide aliased rows
preserved by {name}`LiteralData.normalizeRow` and no generated column, appended column
without a generated expression, and expression that reads only
the old columns: adding the column with NULL and backfilling it from the expression maps each original
row to that row with the stored value of the expression appended. The row order and the original rowids
stay. Proof sketch: the UPDATE maps each row; the assignment law ({name}`assign_derived_append`) and the
alias law ({name}`LiteralData.movedRowid_append`) identify each image. -/
theorem updated_derived_append (context : EvalContext) (rowFree : context.RowFree) (table : Table)
    (column : CatalogColumn) (derived : Expr)
    (wide : table.RowsWide) (aliased : table.RowsAliased)
    (below : derived.readsBelow table.shape.columns.length = true)
    (plain : ∀ old ∈ table.shape.columns, old.generated = none) (newPlain : column.generated = none)
    (stable : ∀ row ∈ table.rows, LiteralData.normalizeRow table.shape.columns row.values = row.values) :
    (LiteralData.updated context (table.appendColumns [(column, .null)])
      [(table.shape.columns.length, derived)] none).rows =
      table.rows.map (fun row =>
        row.appendValues [Value.store column.affinity (derived.eval context row.values)]) := by
  rw [Table.rowsWide_iff_forall] at wide
  rw [Table.RowsAliased_iff_forall] at aliased
  simp only [LiteralData.updated, Table.appendColumns, Table.extendColumns, List.map_cons, List.map_nil,
    Value.store_null, List.map_map]
  apply List.map_congr_left
  intro row member
  simp only [Function.comp_apply, LiteralData.selected, Option.all_none, ite_true]
  rw [assign_derived_append context rowFree table.shape.columns column row derived
    (wide row member) below plain newPlain (stable row member)]
  exact LiteralData.movedRowid_append table.shape.rowidAlias row _ (aliased row member)

/-- A single nullable column starts with the stored NULL cell on every row.
Proof sketch: both table constructors append the same column and map the same cells. -/
theorem Table.appendColumns_null_cells (table : Table) (column : CatalogColumn) :
    table.appendColumns [(column, .null)] =
      table.appendCells column (fun _ => Value.store column.affinity .null) := by rfl

/-- Under the same conditions as {name}`updated_derived_append`, including preservation
of every old row by {name}`LiteralData.normalizeRow`, backfilling the new NULL column
gives the table of stored expression results. Proof sketch: the row equation determines
the update because the table shape is unchanged. -/
theorem updated_derived_table (context : EvalContext) (rowFree : context.RowFree) (table : Table)
    (column : CatalogColumn) (derived : Expr)
    (wide : table.RowsWide) (aliased : table.RowsAliased)
    (below : derived.readsBelow table.shape.columns.length = true)
    (plain : ∀ old ∈ table.shape.columns, old.generated = none) (newPlain : column.generated = none)
    (stable : ∀ row ∈ table.rows, LiteralData.normalizeRow table.shape.columns row.values = row.values) :
    LiteralData.updated context (table.appendColumns [(column, .null)])
      [(table.shape.columns.length, derived)] none = table.appendCells column fun row =>
        Value.store column.affinity (derived.eval context row.values) := by
  have rows := updated_derived_append context rowFree table column derived wide aliased below plain newPlain stable
  simp only [LiteralData.updated] at rows ⊢
  rw [rows]
  rfl

/-- Updating the newly appended column leaves an existing rowid alias untouched.
Proof sketch: the alias is absent or precedes the new position. -/
theorem LiteralData.backfill_noMismatch (context : EvalContext) (table : Table) (column : CatalogColumn)
    (derived : Expr) (aliasBelow : table.shape.rowidAlias.all (· < table.shape.columns.length) = true) :
    updateMismatch context (table.appendColumns [(column, .null)])
      [(table.shape.columns.length, derived)] none = false := by
    unfold LiteralData.updateMismatch
    cases aliasAt : table.shape.rowidAlias with
    | none => simp [Table.appendColumns, Table.extendColumns, aliasAt]
    | some place =>
      simp only [aliasAt, Option.all_some, decide_eq_true_eq] at aliasBelow
      simp [Table.appendColumns, Table.extendColumns, aliasAt, Nat.ne_of_gt aliasBelow]

/-- A safe backfill with no filter or RETURNING clause meets the JSON check.
Proof sketch: only the derived expression can contribute a failure. -/
theorem backfill_json (context : EvalContext) (table : Table) (position : Nat) (derived : Expr)
    (safe : ∀ row, derived.mayFailOn context row = false) :
    updateJsonReady context table [(position, derived)] none [] = true := by
  have one (rows) := anyMayFail_of_safe context rows [derived] (by simp [safe])
  have empty (rows) := anyMayFail_of_safe context rows [] (by simp)
  simp [updateJsonReady, one, empty, returningExpressions_nil]

/-- Appending one cell to each row keeps pairwise uniqueness across old and new rows
when the keys read only old cells. Proof sketch: compare each mixed pair on its prefix. -/
theorem LiteralData.backfill_order {keys : List UniqueKey} {table : Table} (column : CatalogColumn)
    (cell : Row → Value) (wide : table.RowsWide) (unique : table.KeysUnique keys)
    (keysBelow : ∀ key ∈ keys, key.readsBelow table.shape.columns.length = true) :
    updateKeysOrderIndependent keys (table.appendColumns [(column, .null)]).rows
      (table.appendCells column cell).rows = true := by
    unfold LiteralData.updateKeysOrderIndependent
    apply List.all_eq_true.mpr
    intro key member
    apply decide_eq_true
    change ((table.rows.map _).zip (table.rows.map _)).Pairwise _
    rw [List.zip_map', List.pairwise_map]
    refine (unique key member).imp_of_mem fun {first second} atFirst atSecond distinct => ?_
    dsimp only
    have firstWide := Nat.le_of_eq (wide.length_eq atFirst).symm
    have secondWide := Nat.le_of_eq (wide.length_eq atSecond).symm
    exact ⟨(LiteralData.keyEqual_append firstWide secondWide _ _ (keysBelow key member)).trans distinct,
      (LiteralData.keyEqual_append firstWide secondWide _ _ (keysBelow key member)).trans distinct⟩

/-- A ready table stays ready for an assignment to the new column when rowids are in range.
Proof sketch: the alias precedes the appended column and rowids are unchanged. -/
theorem LiteralData.backfill_ready {keys : List UniqueKey} {table : Table} (column : CatalogColumn)
    (cell : Row → Value) (derived : Expr)
    (ready : constraints keys (table.appendCells column (fun _ => Value.store column.affinity .null)) = true)
    (alias : aliasReady table.shape = true) (aliasBelow : table.shape.rowidAlias.all (· < table.shape.columns.length) = true)
    (inRange : table.RowidsInRange) :
    updateReady keys (table.appendColumns [(column, .null)]) [(table.shape.columns.length, derived)]
      (table.appendCells column cell) = true := by
  simp only [updateReady, tableReady, Bool.and_eq_true]
  refine ⟨⟨⟨by rw [Table.appendColumns_null_cells]; exact ready, ?_⟩, ?_⟩, ?_⟩
  · unfold LiteralData.aliasReady at alias ⊢
    cases aliasAt : table.shape.rowidAlias with
    | none => simp [Table.appendColumns, Table.extendColumns, aliasAt]
    | some place =>
      simp only [aliasAt, Option.all_some, decide_eq_true_eq] at aliasBelow alias
      simpa [Table.appendColumns, Table.extendColumns, aliasAt, List.getElem?_append_left aliasBelow] using alias
  · simp [Table.appendColumns, Table.extendColumns]
  · simp only [Table.appendCells, List.all_map, List.all_eq_true, Function.comp_apply, Row.appendValues_eq,
      LiteralData.boundedInteger_iff]
    exact fun row member => (validRowid_iff _).mp ((Table.rowidsInRange_iff_forall _).mp inRange row member)

/-- A safe filter on each input suffices for DELETE without RETURNING.
Proof sketch: use the row checks and the empty projection. -/
theorem deleteJsonReady_of_safe {ctx : Resolved.EvalContext} {table : Table} {filter : Option Resolved.Expr}
    (safe : ∀ row ∈ [] :: table.rows.map Row.values, filter.toList.any (·.mayFailOn ctx row) = false) :
    deleteJsonReady ctx table filter [] = true := by
  simp [deleteJsonReady, Resolved.anyMayFail_of_rows safe, Resolved.returningExpressions_nil]

/-- For any table with wide rows and primary-key positions inside its width, any
new column and cell function of the old values, scanning the table extended by
the function appends the computed cell to each row of the original scan.
Proof sketch: {name}`sourceRows_map` applies because rowids, key cells and key
collations are unchanged. -/
theorem sourceRows_append_cell (table : Table) (column : CatalogColumn) (cell : List Value → Value)
    (wide : table.RowsWide)
    (keysInside : ∀ position ∈ table.shape.primaryKey, position < table.shape.columns.length) :
    sourceRows ({ shape := { table.shape with columns := table.shape.columns ++ [column] },
                  rows := table.rows.map fun row => row.appendValues [cell row.values] } : Table) =
      (sourceRows table).map fun cells => cells ++ [cell cells] := by
  rw [sourceRows_map table { table.shape with columns := table.shape.columns ++ [column] }
    (fun row => row.appendValues [cell row.values])
    rfl rfl rfl ?_ (fun _ _ => by simp [Row.appendValues_eq]) ?_]
  · simp [sourceRows_eq, List.map_map, Row.appendValues_eq, Function.comp_def]
  · intro position member
    simp [List.getElem?_append_left (keysInside position member)]
  · intro row member position inKey
    have inside : position < row.values.length := by rw [(Table.rowsWide_iff_forall _).mp wide row member]; exact keysInside position inKey
    simp [Row.appendValues_eq, List.getD_eq_getElem?_getD, List.getElem?_append_left inside]

/-- For every context whose subqueries do not depend on the outer row, table with wide aliased rows,
preservation of each old row by {name}`LiteralData.normalizeRow`, primary-key positions
inside the columns and no generated column, appended column without a generated
expression, and expression that reads only the old columns: the source rows of the table that backfills
the appended column ({name}`LiteralData.updated`) are the source rows of the old table with the stored
value of the expression appended to each. Rowid order and {lit}`WITHOUT ROWID` order, with key direction
and collation, are those of the old table, whatever the order of the stored rows. Proof sketch: the rows
of the backfilled table are the old rows with a cell appended ({name}`updated_derived_append`); an
appended cell changes neither the rowid nor a key cell nor a key collation, so
{name}`sourceRows_append_cell` transports the scan. -/
theorem sourceRows_updated_derived (context : EvalContext) (rowFree : context.RowFree) (table : Table)
    (column : CatalogColumn) (derived : Expr)
    (wide : table.RowsWide) (aliased : table.RowsAliased)
    (below : derived.readsBelow table.shape.columns.length = true)
    (keysInside : ∀ position ∈ table.shape.primaryKey, position < table.shape.columns.length)
    (plain : ∀ old ∈ table.shape.columns, old.generated = none) (newPlain : column.generated = none)
    (stable : ∀ row ∈ table.rows, LiteralData.normalizeRow table.shape.columns row.values = row.values) :
    sourceRows (LiteralData.updated context (table.appendColumns [(column, .null)])
      [(table.shape.columns.length, derived)] none) =
      (sourceRows table).map fun cells => cells ++ [Value.store column.affinity (derived.eval context cells)] := by
  have result : LiteralData.updated context (table.appendColumns [(column, .null)])
      [(table.shape.columns.length, derived)] none =
      { shape := { table.shape with columns := table.shape.columns ++ [column] },
        rows := table.rows.map fun row =>
          row.appendValues [Value.store column.affinity (derived.eval context row.values)] } :=
    congrArg (fun rows : List Row =>
      ({ shape := { table.shape with columns := table.shape.columns ++ [column] }, rows } : Table))
      (updated_derived_append context rowFree table column derived wide aliased below plain newPlain stable)
  rw [result]
  exact sourceRows_append_cell table column (fun cells =>
    Value.store column.affinity (derived.eval context cells)) wide keysInside

end Belay.Sqlite.Model
