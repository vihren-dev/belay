import Belay.Sqlite.Model.Queries.Steps.GroupStepCovers
import Belay.Sqlite.Model.Certificates.SameResults

set_option doc.verso true

/-!
# The law and the certainty test of the step of a group

The step of a group ({lit}`groupRecordStep`) and the composed step have the same results
({lit}`groupRecordStep_sameResults`): a valid certificate stands for a valid choice of the
composed step with the same run, and a valid choice of the composed step gives a valid
certificate with the same run. So the step of a group is lawful ({lit}`groupRecordStep_lawful`),
and the certainty test of the composed step is a certainty test of the step of a group
({lit}`groupRecordTest`).
-/

namespace Belay.Sqlite.Model.Resolved

open Belay.Sqlite.Model.Bags Belay.Sqlite.Model.Certificates

/-- For each context, query, list of rows and valid choice of the composed step: the choice that
the certificate of the choice stands for has the same run as the choice. Proof sketch: the keys
of the entries are distinct, so each call, column and term reads back the part of the choice that
it reads ({name}`lookup_keyedEntries`). -/
theorem stepChoice_ofStepChoice_run {context : EvalContext} {query : Query} {rows : GroupRows}
    {choice : List CallChoice × ReadersChoice}
    (valid : (composedGroupStep context query).valid rows choice = true) :
    (composedGroupStep context query).shown ((composedGroupStep context query).stepWith rows
        ((GroupCertificate.ofStepChoice query choice).stepChoice query)) =
      (composedGroupStep context query).shown ((composedGroupStep context query).stepWith rows
        choice) := by
  obtain ⟨calls, ⟨columns, terms⟩, having⟩ := choice
  have composed := composedGroupStep_valid context query rows calls columns terms having
  simp only at composed
  rw [composed] at valid
  simp only [Bool.and_eq_true, Step.validAll_map_iff] at valid
  obtain ⟨⟨callsLength, _⟩, ⟨⟨columnsLength, _⟩, ⟨termsLength, _⟩⟩, _⟩ := valid
  simp only [List.length_zipIdx] at columnsLength termsLength
  have callsNodup : ((query.groupCalls.zip calls).map Prod.fst).Nodup := by
    rw [List.map_fst_zip (Nat.le_of_eq callsLength)]
    exact nodup_eraseDups _
  have callsEq : query.groupCalls.map (GroupCertificate.ofStepChoice query
      (calls, (columns, terms), having)).call = calls :=
    map_eq_of_pointwise _ _ _ callsLength fun p member => by
      show ((keyedEntries Prod.fst (fun entry => some entry.2)
        (query.groupCalls.zip calls)).lookup p.1).getD {} = p.2
      rw [lookup_keyedEntries callsNodup member]
      rfl
  have columnsNodup := nodup_zipIdx_zip_positions query.columns columns 0
    (Nat.le_of_eq columnsLength)
  have termsNodup := nodup_zipIdx_zip_positions query.orderBy terms 0 (Nat.le_of_eq termsLength)
  unfold GroupCertificate.stepChoice
  rw [callsEq]
  have left := composedGroupStep_run context query rows calls
    (query.columns.zipIdx.map fun column =>
      ((GroupCertificate.ofStepChoice query (calls, (columns, terms), having)).columnCall column.2,
        (GroupCertificate.ofStepChoice query (calls, (columns, terms), having)).columnRows.lookup
          column.2))
    (query.orderBy.zipIdx.map fun term =>
      (GroupCertificate.ofStepChoice query (calls, (columns, terms), having)).orderRows.lookup
        term.2) having
  have right := composedGroupStep_run context query rows calls columns terms having
  simp only at left right
  rw [show (GroupCertificate.ofStepChoice query (calls, (columns, terms), having)).havingRow =
    having from rfl, left, right]
  rw [zipWith_map_eq_of_pointwise _ _ _ columns (by simpa using columnsLength),
    zipWith_map_eq_of_pointwise _ _ _ terms (by simpa using termsLength)]
  · intro item member
    have row := lookup_keyedEntries (key := fun item : (SortTerm × Nat) × Option (List Value) =>
      item.1.2) (entry := termRowEntry) termsNodup member
    obtain ⟨⟨⟨key, _, _⟩, _⟩, _⟩ := item
    simp only [GroupCertificate.ofStepChoice] at row ⊢
    rw [row]
    cases key <;> rfl
  · intro item member
    have call := lookup_keyedEntries (key := fun item : (Output × Nat) × ColumnChoice =>
      item.1.2) (entry := columnCallEntry) columnsNodup member
    have row := lookup_keyedEntries (key := fun item : (Output × Nat) × ColumnChoice =>
      item.1.2) (entry := columnRowEntry) columnsNodup member
    obtain ⟨⟨_ | _, _⟩, _⟩ := item
    all_goals
      simp only [GroupCertificate.ofStepChoice, GroupCertificate.columnCall] at call row ⊢
      rw [call, row]
      rfl

/-- For each context and query: the step of a group has the results of the composed step
({name}`Step.SameResults`). Proof sketch: a valid certificate stands for a valid choice with the
same run ({name}`stepChoice_valid`, {name}`composedGroupStep_run_stepChoice`), and a valid choice
gives a valid certificate with the same run ({name}`ofStepChoice_valid`,
{name}`stepChoice_ofStepChoice_run`). -/
theorem groupRecordStep_sameResults (context : EvalContext) (query : Query) :
    Step.SameResults (groupRecordStep context query) (composedGroupStep context query) where
  meaning_eq _ := rfl
  sound rows choice valid :=
    ⟨choice.stepChoice query, stepChoice_valid valid,
      (composedGroupStep_run_stepChoice context query rows choice).symm⟩
  covers rows choice valid :=
    ⟨GroupCertificate.ofStepChoice query choice, ofStepChoice_valid valid,
      (composedGroupStep_run_stepChoice context query rows _).symm.trans
        (stepChoice_ofStepChoice_run valid)⟩
  valid_default _ := rfl

/-- For each context and query: the step of a group is lawful. So the meaning of a group permits
a result exactly when a certificate of the group that {name}`GroupCertificate.valid` accepts
gives it ({name}`Query.groupOutcome`). Proof sketch: {name}`Step.lawful_of_sameResults` with
{name}`composedGroupStep_lawful` and {name}`groupRecordStep_sameResults`. -/
theorem groupRecordStep_lawful (context : EvalContext) (query : Query) :
    (groupRecordStep context query).Lawful :=
  Step.lawful_of_sameResults (composedGroupStep_lawful ..) (groupRecordStep_sameResults ..)

/-- The certainty test of the step of a group: the test of the composed step
({name}`composedGroupTest`), true when the test of each call and of each reader is true. Its
decision is {name}`groupRecordCertain`. -/
def groupRecordTest (context : EvalContext) (query : Query) :
    CertaintyTest (groupRecordStep context query) :=
  ((composedGroupTest context query).ofSameResults (groupRecordStep_sameResults ..)).withTest
    (groupRecordCertain context query) fun _ => rfl

/-- For each context, query and list of rows: the sample of the step of a group is the record
that the evaluator gives with the default certificate. -/
theorem groupRecordStep_sample (context : EvalContext) (query : Query) (rows : GroupRows) :
    (groupRecordStep context query).sample rows = query.groupOutcome context rows {} := rfl

end Belay.Sqlite.Model.Resolved
