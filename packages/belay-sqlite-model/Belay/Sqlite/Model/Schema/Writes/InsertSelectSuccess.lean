import Belay.Sqlite.Model.Execution.Dispatch.InsertSelectRun
import Belay.Sqlite.Model.Execution.Dispatch.PlainCounts
import Belay.Sqlite.Model.Mutation.Writes.InsertFitsLaws
import Belay.Sqlite.Model.Mutation.Writes.UpsertInsertedLaws
import Belay.Sqlite.Model.Mutation.Writes.UpsertBoundedLaws

set_option doc.verso true

/-! The success of INSERT from a query (ADR 0017, S6). {lit}`runStatement_insertSelect_none_effects` says
what a run can do: fail and keep the database, or write like an upsert. This module gives the other
direction for a statement without rules (no trigger, no foreign-key check): when the query has one certain
production without a fault, and the rows it hands over meet every constraint of the target, then no
execution of the statement fails, the statement is described by the model, and its result is the target
with those rows appended. -/

namespace Belay.Sqlite.Model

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
