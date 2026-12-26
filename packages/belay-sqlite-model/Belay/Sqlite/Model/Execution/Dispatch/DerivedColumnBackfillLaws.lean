module

public import Belay.Sqlite.Model.Execution.Dispatch.ConnectionStep
public import Belay.Sqlite.Model.Execution.Dispatch.StepSemantics
public import Belay.Sqlite.Model.Expressions.ContextLaws
public import Belay.Sqlite.Model.Expressions.StructureLaws
public import Belay.Sqlite.Model.Mutation.Ddl.AppendConstraintLaws
public import Belay.Sqlite.Model.Mutation.Ddl.DerivedColumnTableLaws
public import Belay.Sqlite.Model.Mutation.Exec -- shake: keep
import Belay.Sqlite.Model.Expressions.EvaluationLaws
import Belay.Sqlite.Model.Mutation.Ddl.AddColumnLaws -- shake: keep (Verso reference)
import Belay.Sqlite.Model.Mutation.Writes.DerivedColumnRowLaws
import Belay.Sqlite.Model.Query.Calm.StatementCalmLaws
import Belay.Sqlite.Model.Query.Eval.StatementContextLaws
import Belay.Sqlite.Model.Query.Eval.StatementSubqueryLaws
import all Belay.Sqlite.Model.Execution.Dispatch.ConnectionStep
import all Belay.Sqlite.Model.Execution.Dispatch.PlainUpdateLaws
import all Belay.Sqlite.Model.Execution.Dispatch.StepSemantics
import all Belay.Sqlite.Model.Execution.Dispatch.WriteExecution
import all Belay.Sqlite.Model.Execution.State.Connection
import all Belay.Sqlite.Model.Execution.State.SqlState

public section

set_option doc.verso true

/-! The table that a successful backfill of an appended column leaves, and its scan (ADR 0017, S6).
The backfill is a plain UPDATE that assigns an expression of the old cells to the appended column. The
laws read the rows and the scan from the actual effect of the UPDATE, not from an assumed row relation. -/

namespace Belay.Sqlite.Model
open Resolved

/-- For every database whose table at the target has the old table's columns with the appended column and
NULL in each row, every successful plain UPDATE that assigns an expression of the old columns to the
appended column leaves the target with the same shape and the old rows with the stored value of the
expression appended. The target must have storage. The old rows must be wide, aliased and
preserved by {name}`LiteralData.normalizeRow`. The old columns and the appended column
must have no generated expression. The expression is evaluated in the
context of the statement. The conclusion holds under the supplied successful effect; it does not say that
the UPDATE succeeds. Proof sketch: the successful-effect law ({name}`table_after_update_ok`) gives the
computed table, and {name}`updated_derived_append` gives its rows. -/
theorem table_after_derived_update (clock : Int) (counters : Counters) (parameters : List Value)
    {database after : Database} {target : Nat} (table : Table) (column : CatalogColumn) (derived : Expr)
    (present : database.table target = some (table.appendColumns [(column, .null)]))
    (aligned : target < database.rows.length)
    (wide : table.RowsWide) (aliased : table.RowsAliased)
    (below : derived.readsBelow table.shape.columns.length = true)
    (plain : ∀ old ∈ table.shape.columns, old.generated = none) (newPlain : column.generated = none)
    (success : (runStatement clock counters parameters
      (.update target [(table.shape.columns.length, derived)] none [] [] none) database).effect = .ok after)
    (stable : ∀ row ∈ table.rows, LiteralData.normalizeRow table.shape.columns row.values = row.values) :
    after.table target = some
      { shape := { table.shape with columns := table.shape.columns ++ [column] },
        rows := table.rows.map fun row => row.appendValues
          [Value.store column.affinity
            (derived.eval (statementContext clock counters parameters database []) row.values)] } := by
  rw [table_after_update_ok clock counters parameters _ none [] [] present aligned success]
  have shape := LiteralData.updated_shape (statementContext clock counters parameters database [])
    (table.appendColumns [(column, .null)]) [(table.shape.columns.length, derived)] none
  rw [Table.appendColumns_shape_single] at shape
  conv =>
    lhs
    arg 1
    change { shape := (LiteralData.updated _ _ _ _).shape, rows := (LiteralData.updated _ _ _ _).rows }
    rw [shape]
  exact congrArg (fun rows : List Row => some
    ({ shape := { table.shape with columns := table.shape.columns ++ [column] }, rows } : Table))
    (updated_derived_append (statementContext clock counters parameters database [])
      (statementContext_nil_rowFree clock counters parameters database) table column derived wide aliased below
      plain newPlain stable)

/-- Under the premises of {name}`table_after_derived_update` and with the primary-key positions of the old
table inside its columns, the source rows of the target after the UPDATE are the source rows of the old
table with the stored value of the expression appended to each. Rowid order and {lit}`WITHOUT ROWID` order,
with direction and collation, are those of the old table, and the old rows can have any order. Proof
sketch: the effect identifies the actual stored table, then {name}`sourceRows_updated_derived` transports
its scan. -/
theorem sourceRows_after_derived_update (clock : Int) (counters : Counters) (parameters : List Value)
    {database after : Database} {target : Nat} (table : Table) (column : CatalogColumn) (derived : Expr)
    (present : database.table target = some (table.appendColumns [(column, .null)]))
    (aligned : target < database.rows.length)
    (wide : table.RowsWide) (aliased : table.RowsAliased)
    (below : derived.readsBelow table.shape.columns.length = true)
    (keysInside : ∀ position ∈ table.shape.primaryKey, position < table.shape.columns.length)
    (plain : ∀ old ∈ table.shape.columns, old.generated = none) (newPlain : column.generated = none)
    (success : (runStatement clock counters parameters
      (.update target [(table.shape.columns.length, derived)] none [] [] none) database).effect = .ok after)
    (stable : ∀ row ∈ table.rows, LiteralData.normalizeRow table.shape.columns row.values = row.values) :
    (after.table target).map sourceRows = some
      ((sourceRows table).map fun cells => cells ++
        [Value.store column.affinity
          (derived.eval (statementContext clock counters parameters database []) cells)]) := by
  rw [table_after_update_ok clock counters parameters _ none [] [] present aligned success]
  simp only [Option.map_some]
  rw [sourceRows_updated_derived _ (statementContext_nil_rowFree clock counters parameters database) table column
    derived wide aliased below keysInside plain newPlain stable]

/-! The rows stored by a backfill assignment and the counters published with them.
The migration proof uses this data fact after selecting the successful UPDATE case. -/

/-- For every connection, position, counts and row-free evaluation context, applying
{name}`Connection.afterWrite` to the database with the updated rows at that position
gives the connection with the rows of {name}`Table.addDerivedColumn` at the position and
some counters. The assignment to the newly appended NULL column must be context-free,
and the original table must have wide, aliased rows preserved by {name}`LiteralData.normalizeRow`.
The old and new columns must have no generated expression, and the assignment reads
only old columns. The write publishes its own counters. Proof sketch: substitute
{name}`updated_derived_append` and move each evaluation to the canonical context. -/
theorem Connection.afterWrite_backfill (connection : Connection) (position : Nat) (counts : Counts)
    {eval : EvalContext} (rowFree : eval.RowFree) (table : Table) {column : CatalogColumn} {expr : Resolved.Expr}
    (wide : table.RowsWide) (aliased : table.RowsAliased)
    (below : expr.readsBelow table.shape.columns.length = true)
    (plain : ∀ old ∈ table.shape.columns, old.generated = none) (newPlain : column.generated = none)
    (contextFree : expr.ContextFree)
    (stable : ∀ row ∈ table.rows, LiteralData.normalizeRow table.shape.columns row.values = row.values) :
    ∃ counters, connection.afterWrite (connection.state.database.setRows position
      (LiteralData.updated eval (table.appendColumns [(column, .null)]) [(table.shape.columns.length, expr)] none).rows) counts =
      { connection with state := { connection.state with
        database := connection.state.database.setRows position (table.addDerivedColumn column expr).rows, counters } } := by
  rw [updated_derived_append eval rowFree table column expr wide aliased below plain newPlain stable]
  have rows : table.rows.map (fun row => row.appendValues [Value.store column.affinity (expr.eval eval row.values)]) =
      (table.addDerivedColumn column expr).rows := by
    rw [Table.addDerivedColumn_rows]
    exact List.map_congr_left fun row _ => by
      rw [contextFree.eval_eq eval (Resolved.EvalContext.plain 0) row.values]
  rw [rows]
  exact ⟨_, rfl⟩

/-! The run of the backfill UPDATE of a derived-column migration (ADR 0017, S6), as the model describes
it: on a table that ADD COLUMN extended with NULL cells, {lit}`UPDATE t SET c = e` of the new column, with an
expression of the old columns that has no fallible call. Under the conditions below,
including stability of old values under normalization, it succeeds without alternatives. It writes the old rows with the stored value of the expression appended. -/

/-- For every clock value, counters, parameters, database, position, old table, new column and
expression: if the database holds at the position the old table with the column appended with NULL cells,
and these hold:

* the old table is admitted and satisfies {name}`Table.NotNull`, {name}`Table.TypesFit`,
  {name}`Table.ChecksHold` and {name}`Table.KeysUnique` for the keys of the position
  ({name}`Database.keys`);
* {name}`LiteralData.normalizeRow` preserves each old row's values,
* each CHECK constraint and each key reads only columns below the old width;
* the new column has no NOT NULL, no STRICT type, no CHECK and no generated expression, and no old column
  is generated;
* the old shape passes {name}`LiteralData.aliasReady`, and its rowid alias, if it has one, is an old
  column;
* the expression reads only old columns and has no fallible call ({name}`Resolved.Expr.isFallibleCall`),

then the run of the UPDATE of the new column to the expression, without filter, RETURNING, subqueries or
rules, is ready, has no alternative execution, and succeeds with the database whose table at the position
has the old rows with the stored value of the expression appended ({name}`Table.appendCells`). In plain
words, the backfill of a derived column cannot fail. The model has no limit on the size of a record, so
the length of a row is no condition. Proof sketch: the UPDATE gives the old rows with a cell appended
({name}`updated_derived_append`); {name}`Table.appendCells_checked` gives the write check of that table and
the ready check of the table before it; the alias is not assigned, so no rowid moves; the expression has
no fault ({name}`Resolved.Expr.fault_of_plain_at`). The keys read only old cells, so
{name}`LiteralData.keyEqual_append` and the original uniqueness also rule out a conflict
between the new key of one row and the old key of another. -/
theorem runStatement_backfill_ok (clock : Int) (counters : Counters) (parameters : List Value)
    {database : Database} {position : Nat} {table : Table} {column : CatalogColumn} {derived : Resolved.Expr}
    (present : database.table position = some (table.appendColumns [(column, .null)]))
    (admitted : table.Admitted) (notNull : table.NotNull) (fits : table.TypesFit) (holds : table.ChecksHold)
    (unique : table.KeysUnique (database.keys position (table.appendColumns [(column, .null)])))
    (checksBelow : ∀ check ∈ table.shape.allChecks, check.condition.readsBelow table.shape.columns.length = true)
    (keysBelow : ∀ key ∈ database.keys position (table.appendColumns [(column, .null)]),
      key.readsBelow table.shape.columns.length = true)
    (nullable : column.notNull = false) (loose : column.strictType = none) (unchecked : column.checks = [])
    (newPlain : column.generated = none) (plain : ∀ old ∈ table.shape.columns, old.generated = none)
    (alias : LiteralData.aliasReady table.shape = true)
    (aliasBelow : table.shape.rowidAlias.all (· < table.shape.columns.length) = true)
    (below : derived.readsBelow table.shape.columns.length = true)
    (safe : derived.any Resolved.Expr.isFallibleCall = false)
    (stable : ∀ row ∈ table.rows, LiteralData.normalizeRow table.shape.columns row.values = row.values) :
    let run := runStatement clock counters parameters
      (.update position [(table.shape.columns.length, derived)] none [] [] none) database
    run.ready = true ∧ run.alternatives = [] ∧
      run.effect = .ok (database.setRows position (table.appendCells column fun row =>
        Value.store column.affinity
          (derived.eval (statementContext clock counters parameters database []) row.values)).rows) := by
  intro run
  have result := updated_derived_table (statementContext clock counters parameters database [])
    (statementContext_nil_rowFree clock counters parameters database) table
    column derived admitted.rowsWide admitted.rowsAliased below plain newPlain stable
  have checked := Table.appendCells_checked (cell := fun row =>
      Value.store column.affinity (derived.eval (statementContext clock counters parameters database []) row.values))
    admitted.rowsWide notNull fits holds unique
    admitted.rowidsDistinct checksBelow keysBelow nullable loose unchecked
  have ready := Table.appendCells_checked (cell := fun _ => Value.store column.affinity .null) admitted.rowsWide notNull
    fits holds unique admitted.rowidsDistinct checksBelow keysBelow nullable loose unchecked
  have noMismatch := LiteralData.backfill_noMismatch
    (statementContext clock counters parameters database []) table column derived aliasBelow
  have noFault : ∀ row, derived.mayFailOn (statementContext clock counters parameters database []) row = false := by
    intro row
    rw [Resolved.Expr.mayFailOn_eq, Resolved.Expr.fault_of_plain_at _ row _ _ derived safe]
    · rfl
    · simp [EvalContext.quietAt_iff, statementContext_nil, EvalContext.plain_subqueries]
    · simp [EvalContext.certainAt_iff, statementContext_nil, EvalContext.plain_subqueries]
  simp only [run, runStatement, updateOutcome, present, StatementRun.withKeys, Option.map_none, noMismatch, Bool.false_eq_true,
    ite_false,
    checkedWrite]
  rw [result]
  simp only [checked.1, checked.2, Bool.and_self, ite_true]
  refine ⟨?_, trivial, ?_⟩
  rotate_left
  · trivial
  rw [LiteralData.backfill_ready column _ derived ready.1 alias aliasBelow admitted.rowidsInRange,
    subqueriesPlain_nil, backfill_index _ _ table column admitted.rowsWide stable, backfill_json _ _ _ derived noFault,
    LiteralData.backfill_order column _ admitted.rowsWide unique keysBelow]
  rfl

end Belay.Sqlite.Model
