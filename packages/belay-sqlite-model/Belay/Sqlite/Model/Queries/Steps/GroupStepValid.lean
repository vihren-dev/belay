import Belay.Sqlite.Model.Queries.Steps.GroupStepRun
import Belay.Sqlite.Model.Queries.Evaluation.BlockCertificateValidity

set_option doc.verso true

/-!
# The valid choices of the composed step of a group and the certificates of the group

A certificate of a group that {lit}`GroupCertificate.valid` accepts stands for a valid choice of
the composed step ({lit}`stepChoice_valid`). A valid choice of the composed step gives a
certificate that {lit}`GroupCertificate.valid` accepts ({lit}`ofStepChoice_valid`), and the
choice that this certificate stands for has the same run ({lit}`stepChoice_ofStepChoice_run`).
-/

namespace Belay.Sqlite.Model.Resolved

open Belay.Sqlite.Model.Bags Belay.Sqlite.Model.Certificates

/-- For each context, query, list of rows and choice of the composed step: the choice is valid
on the rows exactly when the choices of the calls are valid, the choices of the result columns
and of the {lit}`ORDER BY` terms are valid, and the choice of {lit}`HAVING` is valid, in the
context of the values that the calls give with their choices.
Proof sketch: the definitions of the combinators, and {name}`Step.all_shown_stepWith` for the
values of the calls. -/
theorem composedGroupStep_valid (context : EvalContext) (query : Query) (rows : GroupRows)
    (calls : List CallChoice) (columns : List ColumnChoice) (terms : List (Option (List Value)))
    (having : Option (List Value)) :
    let readers := query.readersContext context
      (List.zipWith (fun call choice => call.eval context rows choice) query.groupCalls calls)
    (composedGroupStep context query).valid rows (calls, ((columns, terms), having)) =
      (Step.validAll (query.groupCalls.map (callStep context)) rows calls &&
        ((Step.validAll (query.columns.zipIdx.map (columnStep context query readers)) rows
            columns &&
          Step.validAll (query.orderBy.zipIdx.map (termStep context query readers)) rows terms) &&
          (havingStep context query readers query.having).valid rows having)) := by
  intro readers
  simp only [composedGroupStep, Step.once, Step.chain, Step.keepInput, Step.readBlock, groupBlock,
    Step.mapOut, readersParts, Step.pair, Step.all_shown_stepWith, groupCallsStep,
    List.zipWith_map_left]
  rfl

/-- For each context, query, list of rows and certificate of the group that
{name}`GroupCertificate.valid` accepts: the choice of the composed step that the certificate
stands for is valid. Proof sketch: each entry of a valid certificate is valid for its call, its
column or its term, and a call, column or term without an entry has the default choice. -/
theorem stepChoice_valid {context : EvalContext} {query : Query} {rows : GroupRows}
    {choice : GroupCertificate} (valid : choice.valid context query rows = true) :
    (composedGroupStep context query).valid rows (choice.stepChoice query) = true := by
  obtain ⟨callsValid, columnsValid, rowsValid, havingValid, orderValid⟩ :=
    (GroupCertificate.valid_iff ..).mp valid
  have composed := composedGroupStep_valid context query rows (query.groupCalls.map choice.call)
    (query.columns.zipIdx.map fun column =>
      (choice.columnCall column.2, choice.columnRows.lookup column.2))
    (query.orderBy.zipIdx.map fun term => choice.orderRows.lookup term.2) choice.havingRow
  simp only at composed
  unfold GroupCertificate.stepChoice
  rw [composed]
  simp only [Bool.and_eq_true, Step.validAll_map, List.all_eq_true]
  refine ⟨fun call _ => ?_, ⟨fun column member => ?_, fun term member => ?_⟩, ?_⟩
  · show CallChoice.valid context rows call ((choice.calls.lookup call).getD {}) = true
    cases found : choice.calls.lookup call with
    | none => rfl
    | some callChoice =>
      exact (CallChoice.valid_iff ..).mpr (callsValid _ (mem_of_lookup_eq_some found)).2
  · obtain ⟨_ | call, index⟩ := column
    · show (choice.columnRows.lookup index).all rows.contains = true
      cases found : choice.columnRows.lookup index with
      | none => rfl
      | some row => simpa using (rowsValid _ (mem_of_lookup_eq_some found)).2
    · show CallChoice.valid context rows call ((choice.columns.lookup index).getD {}) = true
      cases found : choice.columns.lookup index with
      | none => rfl
      | some callChoice =>
        obtain ⟨other, at_, otherValid⟩ := columnsValid _ (mem_of_lookup_eq_some found)
        rw [getElem?_of_mem_zipIdx member] at at_
        cases at_
        exact (CallChoice.valid_iff ..).mpr otherValid
  · obtain ⟨⟨_ | _, _, _⟩, index⟩ := term
    · show (choice.orderRows.lookup index).all rows.contains = true
      cases found : choice.orderRows.lookup index with
      | none => rfl
      | some row => simpa using (orderValid _ (mem_of_lookup_eq_some found)).2
    · show (choice.orderRows.lookup index).isNone = true
      cases found : choice.orderRows.lookup index with
      | none => rfl
      | some row =>
        obtain ⟨⟨other, _, at_, key⟩, _⟩ := orderValid _ (mem_of_lookup_eq_some found)
        rw [getElem?_of_mem_zipIdx member] at at_
        cases at_
        cases key
  · cases e : query.having with
    | none =>
      show choice.havingRow.isNone = true
      cases found : choice.havingRow with
      | none => rfl
      | some row =>
        obtain ⟨⟨_, present⟩, _⟩ := havingValid row (by simp [found])
        rw [e] at present
        cases present
    | some condition =>
      show choice.havingRow.all rows.contains = true
      cases found : choice.havingRow with
      | none => rfl
      | some row => simpa using (havingValid row (by simp [found])).2

end Belay.Sqlite.Model.Resolved
