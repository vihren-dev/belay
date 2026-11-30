import Belay.Sqlite.Model.Queries.Steps.GroupStep

set_option doc.verso true

/-!
# The run of the composed step of a group with a certificate

A certificate of a group stands for a choice of the composed step
({lit}`GroupCertificate.stepChoice`), and the run of the composed step with that choice is the
record of the group that the evaluator gives with the certificate
({lit}`composedGroupStep_run_stepChoice`). So the evaluator with a certificate is a run of the
composed step.
-/

namespace Belay.Sqlite.Model.Resolved

open Belay.Sqlite.Model.Bags Belay.Sqlite.Model.Certificates

/-- For each context, query and function {lit}`value` of the calls: the context of the readers
for the values of the calls of {name}`Query.groupCalls` under {lit}`value` is the context with
the value of each call of {lit}`Query.aggregates` under {lit}`value`. Proof sketch: each call of
the query is a call of {name}`Query.groupCalls` ({name}`List.mem_eraseDups`), and the lookup of
a key in the pairs of the keys with their values gives its value ({name}`lookup_zip_map`). -/
theorem readersContext_map (context : EvalContext) (query : Query) (value : Aggregate → Value) :
    query.readersContext context (query.groupCalls.map value) =
      { context with aggregates := query.aggregates.map value } := by
  unfold Query.readersContext
  congr 1
  refine List.map_congr_left fun call member => ?_
  have inCalls : call ∈ query.groupCalls := List.mem_eraseDups.mpr member
  rw [lookup_zip_map value inCalls]
  rfl

/-- For each context, query, list of rows and certificate {lit}`choice` of the group: the run of
the composed step with the choice that the certificate stands for shows the record of the group
that the evaluator gives with the certificate ({name}`Query.groupOutcome`). Other proofs use it
for the agreement of the step of a group with the evaluator. Proof sketch: the calls give the
values of the context of the group ({name}`readersContext_map`); then each column, each term
and {lit}`HAVING` read the row of the entry of the certificate, or the row of the evaluator. -/
theorem composedGroupStep_run_stepChoice (context : EvalContext) (query : Query)
    (rows : GroupRows) (choice : GroupCertificate) :
    (composedGroupStep context query).shown
        ((composedGroupStep context query).stepWith rows (choice.stepChoice query)) =
      query.groupOutcome context rows choice := by
  have run := composedGroupStep_run context query rows (query.groupCalls.map choice.call)
    (query.columns.zipIdx.map fun column =>
      (choice.columnCall column.2, choice.columnRows.lookup column.2))
    (query.orderBy.zipIdx.map fun term => choice.orderRows.lookup term.2) choice.havingRow
  simp only [List.zipWith_map_right, List.zipWith_self] at run
  unfold GroupCertificate.stepChoice
  have readers : query.readersContext context (query.groupCalls.map fun call =>
      call.eval context rows (choice.call call)) = query.groupContext context rows choice :=
    readersContext_map ..
  rw [run, readers]
  have keep : (havingStep context query (query.groupContext context rows choice)
      query.having).shown ((havingStep context query (query.groupContext context rows choice)
        query.having).stepWith rows choice.havingRow) = query.keepsGroup context rows choice := by
    unfold Query.keepsGroup
    cases query.having <;> rfl
  have output : (query.columns.zipIdx.map fun column =>
      (columnStep context query (query.groupContext context rows choice) column).shown
        ((columnStep context query (query.groupContext context rows choice) column).stepWith rows
          (choice.columnCall column.2, choice.columnRows.lookup column.2))) =
      (query.groupRecord context rows choice).1 := by
    unfold Query.groupRecord
    refine List.map_congr_left ?_
    rintro ⟨_ | _, _⟩ _ <;> rfl
  have sort : query.sortValues (query.groupRecord context rows choice).1
      (query.orderBy.zipIdx.map fun term =>
        (termStep context query (query.groupContext context rows choice) term).shown
          ((termStep context query (query.groupContext context rows choice) term).stepWith rows
            (choice.orderRows.lookup term.2))) = (query.groupRecord context rows choice).2 := by
    unfold Query.sortValues
    rw [List.zipWith_map_right, List.zipWith_self]
    conv => rhs; unfold Query.groupRecord
    refine List.map_congr_left ?_
    rintro ⟨⟨_ | _, _, _⟩, _⟩ _ <;> rfl
  unfold Query.readersOutcome Query.groupOutcome
  show (if _ then _ else _) = _
  rw [keep, output, sort]

end Belay.Sqlite.Model.Resolved
