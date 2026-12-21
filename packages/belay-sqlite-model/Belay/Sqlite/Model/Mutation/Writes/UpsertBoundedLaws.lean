module

public import Belay.Sqlite.Model.Mutation.Writes.LiteralData
public import Belay.Sqlite.Model.Mutation.Writes.UpsertRun
import all Belay.Sqlite.Model.Mutation.Writes.LiteralData
import all Belay.Sqlite.Model.Mutation.Writes.UpsertRun
import all Belay.Sqlite.Model.Mutation.Writes.Upsert
import Belay.Sqlite.Model.Catalog.DatabaseFactChecksLaws
import Belay.Sqlite.Model.Catalog.DatabaseFactsLaws
import Belay.Sqlite.Model.Mutation.Writes.UpsertInsertedLaws

public section

set_option doc.verso true

/-! The support check of an upsert of rows that meet every constraint (ADR 0017, S6). The upsert is ready
({lit}`LiteralData.upsertReady`) when the table is ready, its rowid alias is an integer column, every row
has one stored cell for each column, each clause assigns existing columns, and the rowids that the upsert
reaches are signed 64-bit integers. For rows that meet every constraint, the last test follows from the
rowids of the final table: every rowid that the upsert reaches is a rowid of that table. -/

namespace Belay.Sqlite.Model
namespace LiteralData

/-- For every context, keys, policy, clauses, table and supplied rows with the premises of
{name}`upsertSummary_inserted`: if the rowids of the table after {name}`inserted` are bounded, the reached
rows of the upsert are bounded ({name}`upsertBounded`). Proof sketch: induction on the rows as for
{name}`upsertSummary_inserted`; the rowid of the proposed row and the rows of the table after it are rows of
the final table. -/
theorem upsertBounded_inserted (context : Resolved.EvalContext) (keys : List UniqueKey)
    (policy : Resolved.ConflictPolicy) (clauses : List Resolved.ConflictClause) :
    ∀ (table : Table) (rows : List (List Value)), (∀ values ∈ rows, aliasMismatch table.shape values = false) →
      constraints keys (inserted table rows) = true → rowidsDistinct (inserted table rows) = true →
      (inserted table rows).rows.all (fun row => boundedInteger row.rowid) = true →
      upsertBounded (upsertSteps context keys policy clauses table rows) = true
  | table, [], _, _, _, _ => by simp [upsertSteps, upsertBounded]
  | table, values :: rest, alias, passes, distinct, bounded => by
    have whole : inserted table (values :: rest) = inserted (insertRow table values) rest := rfl
    rw [whole] at passes distinct bounded
    obtain ⟨added, appended⟩ := inserted_rows_prefix (insertRow table values) rest
    have shape : (inserted (insertRow table values) rest).shape = (insertRow table values).shape :=
      shape_inserted _ _
    have first := upsertRow_insertRow context keys policy clauses table values
      (alias values (List.mem_cons_self ..)) (constraints_of_appended shape appended passes) (by
        simp only [Table.rowidsDistinct_iff, Table.rowidsDistinct_iff_nodup] at distinct ⊢
        rw [appended, List.map_append] at distinct
        exact (List.pairwise_append.mp distinct).1)
    have later := upsertBounded_inserted context keys policy clauses (insertRow table values) rest
      (fun other member => by simpa [insertRow] using alias other (List.mem_cons_of_mem _ member)) passes distinct
      bounded
    rw [appended, List.all_append, Bool.and_eq_true] at bounded
    simp only [upsertSteps, first, upsertBounded, List.all_cons, Bool.and_eq_true] at later ⊢
    refine ⟨⟨?_, bounded.1⟩, later⟩
    exact List.all_eq_true.mp bounded.1 (proposedRow table values) (by simp [insertRow, proposedRow])

/-- A successful summary collects exactly the rows written by its successful steps.
Proof sketch: induct over steps and discard errors using success of the summary. -/
theorem writtenRows_of_summary (table : Table) :
    ∀ (steps : List LiteralData.UpsertStep) {final : Table} {written : List Row},
      LiteralData.upsertSummary table steps = .ok (final, written) → (steps.flatMap fun step => match step.result with
        | .ok (_, rows) => rows.toList
        | .error _ => []) = written
  | [], _, _, summary => by
    simp only [LiteralData.upsertSummary, Except.ok.injEq, Prod.mk.injEq] at summary
    simp [summary.2]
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
        have tail := writtenRows_of_summary next rest later
        simp [result, ← summary.2, ← tail]

/-- Upsert readiness checks the original constraints, alias, stored rows, assignments
and rowid bounds. Proof sketch: expand readiness and the original table check. -/
theorem upsertReady_eq (keys : List UniqueKey) (table : Table) (clauses : List Resolved.ConflictClause)
    (rows : List (List Value)) (steps : List UpsertStep) :
    upsertReady keys table clauses rows steps = (
  constraints keys table && aliasReady table.shape &&
  rows.all (fun values => values.length == table.shape.columns.length &&
    (table.shape.columns.zip values).all (fun (column, value) => storedForm column.affinity value)) &&
  clauses.all (fun clause => match clause.action with
    | .nothing => true
    | .update assignments _ => assignments.all fun (position, _) => (table.shape.columns[position]?).isSome) &&
  upsertBounded steps) := by rfl

end LiteralData
end Belay.Sqlite.Model
