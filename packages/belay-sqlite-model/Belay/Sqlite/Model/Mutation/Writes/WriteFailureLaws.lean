module

public import Belay.Sqlite.Model.Mutation.Writes.WriteFailure
public import Belay.Sqlite.Model.Mutation.Writes.UpsertRun
public import Belay.Sqlite.Model.Mutation.Writes.Upsert
public import Belay.Sqlite.Model.Mutation.Writes.LiteralData
public import Belay.Sqlite.Model.Mutation.Writes.TableFailure
import all Belay.Sqlite.Model.Mutation.Writes.TableFailure
import all Belay.Sqlite.Model.Mutation.Writes.WriteFailure
import all Belay.Sqlite.Model.Mutation.Writes.UpsertRun
import all Belay.Sqlite.Model.Mutation.Writes.Upsert
import Belay.Sqlite.Model.Mutation.Writes.TableFailureLaws

public section

set_option doc.verso true

namespace Belay.Sqlite.Model
namespace LiteralData

/-- For every list of keys, table and rows: if the table with the rows of {name}`checkedPrefix`
inserted fails {name}`constraints` of the keys or {name}`rowidsDistinct`, then
{name}`insertFailure` gives some failure. Proof sketch: the fallback of {name}`insertFailure` is
{name}`firstFailure` of that table ({name}`firstFailure_isSome`). -/
theorem insertFailure_isSome {keys : List UniqueKey} {table : Table} {values : List (List Value)}
    (fails : ¬(constraints keys (inserted table (checkedPrefix table values)) &&
      rowidsDistinct (inserted table (checkedPrefix table values))) = true) :
    (insertFailure keys table values).isSome := by
  unfold insertFailure
  have whole := firstFailure_isSome fails
  simp only [Option.orElse]
  split
  · rfl
  · exact whole

/-- For every flag, list of keys, table, row and error: if {name}`checkedRow` fails with the error,
then {name}`firstFailureWith` of the flag and the table gives some failure. Proof sketch:
{name}`checkedRow` fails only when the table fails its checks, and then
{name}`firstFailureWith_isSome` applies. -/
theorem checkedRow_failure {lateFirst : Bool} {keys : List UniqueKey} {next : Table} {written : Row}
    {reason : ExecutionError} (failed : checkedRow keys next written = .error reason) :
    (firstFailureWith lateFirst keys next).isSome := by
  simp only [checkedRow] at failed
  split at failed
  · simp at failed
  · exact firstFailureWith_isSome (by assumption)

/-- For every row of an INSERT with clauses or algorithms and every error other than
{name}`ExecutionError.datatypeMismatch`: if {name}`upsertRow` fails with the error, then
{name}`upsertRowFailure` gives some failure. Proof sketch: follow the branches of
{name}`upsertRow`; a row that fails by itself has its {name}`rowFailure`
({name}`rowFailure_eq_none` gives the converse), a key that blocks the row is in the list of
conflicting keys, and a failed {name}`checkedRow` has a {name}`firstFailure`
({name}`checkedRow_failure`). -/
theorem upsertRowFailure_isSome {context : Resolved.EvalContext} {keys : List UniqueKey} {policy : Resolved.ConflictPolicy}
    {clauses : List Resolved.ConflictClause} {table : Table} {values : List Value} {reason : ExecutionError}
    (failed : upsertRow context keys policy clauses table values = .error reason) (typed : reason ≠ .datatypeMismatch) :
    (upsertRowFailure context keys policy clauses table values).isSome := by
  unfold upsertRowFailure
  cases single : rowFailure table.shape (proposedRow table values) with
  | some _ => simp [single]
  | none =>
    obtain ⟨nulls, types, checks⟩ := rowFailure_eq_none single
    simp only [single, Option.orElse]
    unfold upsertRow at failed
    by_cases alias : aliasMismatch table.shape values = true
    · simp only [alias, ↓reduceIte] at failed; exact absurd (by injection failed with failed; exact failed.symm) typed
    simp only [alias, nulls, types, checks, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at failed
    cases found : handlingClause keys clauses table (proposedRow table values) with
    | some pair =>
      obtain ⟨clause, existing⟩ := pair
      simp only [found] at failed ⊢
      cases action : clause.action with
      | nothing => simp [action] at failed
      | update assignments filter =>
        simp only [action, updateExisting] at failed ⊢
        split at failed
        · simp at failed
        · split at failed
          · exact absurd (by injection failed with failed; exact failed.symm) typed
          · exact checkedRow_failure failed
    | none =>
      simp only [found, insertChecked] at failed ⊢
      cases blocking : blockingKey keys policy.keys table (proposedRow table values) with
      | some index =>
        have member := List.mem_of_find?_eq_some blocking
        have holds := List.find?_some blocking
        split
        · rename_i empty
          have := List.filter_eq_nil_iff.mp empty index member
          simp_all
        · rfl
      | none =>
        simp only [blocking] at failed
        split
        · exact checkedRow_failure failed
        · rfl

/-- For every table, list of rows, error, table {lit}`reached` and written rows: if
{name}`upsertSummary` of the steps ({name}`upsertSteps`) fails with the error, then the steps
have a last step, and {name}`upsertRow` of its table and values fails with the same error. Proof
sketch: induction over the rows; the steps end at the first row that fails. -/
theorem upsertSteps_error {context : Resolved.EvalContext} {keys : List UniqueKey}
    {policy : Resolved.ConflictPolicy} {clauses : List Resolved.ConflictClause} :
    ∀ {table : Table} {rows : List (List Value)} {reason : ExecutionError} {reached : Table} {written : List Row},
    upsertSummary table (upsertSteps context keys policy clauses table rows) = .error (reason, reached, written) →
    ∃ step, (upsertSteps context keys policy clauses table rows).getLast? = some step ∧
      upsertRow context keys policy clauses step.before step.values = .error reason := by
  intro table rows
  induction rows generalizing table with
  | nil => simp [upsertSteps, upsertSummary]
  | cons values rest restError =>
    intro reason reached written summary
    simp only [upsertSteps] at summary ⊢
    cases row : upsertRow context keys policy clauses table values with
    | error error =>
      simp only [row, upsertSummary] at summary ⊢
      injection summary with summary; injection summary with summary
      exact ⟨_, rfl, by simp [row, summary]⟩
    | ok pair =>
      obtain ⟨next, out⟩ := pair
      simp only [row, upsertSummary] at summary ⊢
      split at summary
      · rename_i later laterReached laterWritten laterSummary
        injection summary with summary; injection summary with same _
        obtain ⟨step, last, stepError⟩ := restError laterSummary
        refine ⟨step, ?_, same ▸ stepError⟩
        cases steps : upsertSteps context keys policy clauses next rest with
        | nil => simp [steps] at last
        | cons _ _ => simp_all [List.getLast?_cons_cons]
      · simp at summary

/-- The first alias mismatch ends the prefix checked for constraint errors.
Proof sketch: unfold the prefix selection. -/
theorem checkedPrefix_eq (table : Table) (values : List (List Value)) :
    checkedPrefix table values =
      match values.findIdx? (aliasMismatch table.shape) with
      | some index => values.take index
      | none => values := by rfl

end LiteralData
end Belay.Sqlite.Model
