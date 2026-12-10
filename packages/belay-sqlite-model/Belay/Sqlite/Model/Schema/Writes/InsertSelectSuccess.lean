import Belay.Sqlite.Model.Schema.Writes.UpsertInsertedReady

set_option doc.verso true

/-! The success of INSERT from a query (ADR 0017, S6). {lit}`runStatement_insertSelect_none_effects` says
what a run can do: fail and keep the database, or write like an upsert. This module gives the other
direction for a statement without rules (no trigger, no foreign-key check): when the query has one certain
production without a fault, and the rows it hands over meet every constraint of the target, then no
execution of the statement fails, the statement is described by the model, and its result is the target
with those rows appended. -/

namespace Belay.Sqlite.Model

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

/-- For every table and reached rows of an upsert whose summary succeeds, the rows written by the steps
({name}`LiteralData.upsertWritten`) are the written rows of the summary. Proof sketch: induction on the
steps; a successful summary has a successful result at every step. -/
theorem LiteralData.upsertWritten_of_summary (table : Table) :
    ∀ (steps : List LiteralData.UpsertStep) {final : Table} {written : List Row},
      LiteralData.upsertSummary table steps = .ok (final, written) → LiteralData.upsertWritten steps = written
  | [], _, _, summary => by
    simp only [LiteralData.upsertSummary, Except.ok.injEq, Prod.mk.injEq] at summary
    simp [LiteralData.upsertWritten, summary.2]
  | step :: rest, _, _, summary => by
    unfold LiteralData.upsertSummary at summary
    cases result : step.result with
    | error reason => simp [result] at summary
    | ok pair =>
      obtain ⟨next, wrote⟩ := pair
      cases later : LiteralData.upsertSummary next rest with
      | error failure => obtain ⟨reason, reached, more⟩ := failure; simp [result, later] at summary
      | ok done =>
        obtain ⟨last, more⟩ := done
        simp only [result, later, Except.ok.injEq, Prod.mk.injEq] at summary
        have tail := LiteralData.upsertWritten_of_summary next rest later
        simp [LiteralData.upsertWritten, result, ← summary.2, ← tail]

/-- For every clock, evaluation context, database, target position, table, INSERT cells,
conflict clauses, algorithm, subquery flag and list of input rows, consider the outcome of
this production with no source failure and no write rules. If the projected cells meet
{name}`InsertFits` and every conflict assignment addresses a target column, the outcome
succeeds with only the target rows replaced by those of {name}`LiteralData.inserted`,
is ready, and records exactly the appended rows as its written rows. The claim is about
one production, so it applies to both the model's run and each alternative scan.
Proof sketch: the constraints make the upsert summary succeed. Its inserted rows give
the effect, its readiness checks, and the written suffix. -/
theorem insertSelectOutcome_fits (clock : Int) (ctx : Resolved.EvalContext) (database : Database)
    (target : Nat) (table : Table) (cells : List Resolved.SourceCell) (clauses : List Resolved.ConflictClause)
    (algorithm : Option ConflictAlgorithm) (plain : Bool) (rows : List (List Value))
    (fits : InsertFits (database.keys target table) table (insertSelectRows ctx table.shape.columns cells rows))
    (clauseColumns : clauses.all (fun clause => match clause.action with
      | .nothing => true
      | .update assignments _ => assignments.all fun (position, _) => (table.shape.columns[position]?).isSome) = true) :
    let outcome := insertSelectOutcome clock ctx database target table cells clauses algorithm none plain ⟨rows, none⟩
    let inserted := LiteralData.inserted table (insertSelectRows ctx table.shape.columns cells rows)
    outcome.effect = .ok (database.setRows target inserted.rows) ∧ outcome.ready = true ∧
      outcome.keyRows = some (inserted.rows.drop table.rows.length) := by
  dsimp only
  have passes : LiteralData.constraints (database.keys target table) (LiteralData.inserted table (insertSelectRows
      ctx table.shape.columns cells rows)) = true := by
    simp [LiteralData.constraints, fits.notNull, fits.typed, fits.checked, fits.keysDistinct]
  have summary := LiteralData.upsertSummary_inserted ctx
    (database.keys target table) (database.catalog.writePolicy target table.shape algorithm) clauses table _ fits.aliasFree
    passes fits.rowidsDistinct
  obtain ⟨added, appended⟩ := LiteralData.inserted_rows_prefix table (insertSelectRows
    ctx table.shape.columns cells rows)
  have tableOk : LiteralData.tableReady (database.keys target table) table = true :=
    LiteralData.constraints_of_appended (LiteralData.shape_inserted _ _) appended passes
  have readyRun : LiteralData.upsertReady (database.keys target table) table clauses
      (insertSelectRows ctx
        table.shape.columns cells rows)
      (LiteralData.upsertSteps ctx
        (database.keys target table) (database.catalog.writePolicy target table.shape algorithm) clauses table
        (insertSelectRows ctx
          table.shape.columns cells rows)) = true := by
    have bounded := LiteralData.upsertBounded_inserted
      ctx (database.keys target table)
      (database.catalog.writePolicy target table.shape algorithm) clauses table _ fits.aliasFree passes
      fits.rowidsDistinct fits.rowidsBounded
    simp only [LiteralData.upsertReady, Bool.and_eq_true]
    exact ⟨⟨⟨⟨tableOk, fits.aliasInteger⟩, by simpa using fits.stored⟩, clauseColumns⟩, bounded⟩
  have written := LiteralData.upsertWritten_of_summary table _ summary
  simp [insertSelectOutcome, summary, StatementRun.withKeys, readyRun, written]


end Belay.Sqlite.Model
