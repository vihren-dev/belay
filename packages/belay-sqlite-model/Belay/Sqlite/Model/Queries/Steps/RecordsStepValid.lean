import Belay.Sqlite.Model.Queries.Steps.RecordsStep

set_option doc.verso true

/-!
# The choice of a block certificate in the step of the records

The choice that a block certificate gives to the step of the records
({lit}`BlockCertificate.recordsChoice`) is valid when each group entry of the certificate is
valid for its group. So the meaning of the kept rows permits the records of the evaluator with a
valid certificate, and the sample of the step is the records with the default certificate.
-/

namespace Belay.Sqlite.Model.Resolved

open Belay.Sqlite.Model.Bags Belay.Sqlite.Model.Certificates

/-- For each context, query, block certificate and list of rows, if each group entry of the
certificate is valid for its group ({name}`GroupCertificate.valid`): the certificate that the
block certificate gives for the list ({name}`BlockCertificate.group`) is valid for the list.
Proof sketch: a list without an entry gets the default certificate, which is valid; a list with
an entry gets the first entry for it, which is valid by the hypothesis. -/
theorem BlockCertificate.group_valid {context : EvalContext} {query : Query}
    {certificate : BlockCertificate}
    (entries : ∀ entry ∈ certificate.groups, entry.2.valid context query entry.1 = true)
    (group : List (List Value)) : (certificate.group group).valid context query group = true := by
  unfold BlockCertificate.group
  cases found : certificate.groups.lookup group with
  | none => exact (groupRecordStep_lawful context query).valid_default group
  | some choice => exact entries _ (mem_of_lookup_eq_some found)

/-- For each context, query, block certificate and list of kept rows, if each group entry of the
certificate is valid for its group: the choice of the certificate for the step of the records
({name}`BlockCertificate.recordsChoice`) is valid on the kept rows. For a query that is not an
aggregate query, the choice is always valid.
Proof sketch: for an aggregate query, {name}`Step.validEach_map` and
{name}`BlockCertificate.group_valid` on each group; any other query does not check the choice. -/
theorem recordsChoice_valid {context : EvalContext} {query : Query}
    {certificate : BlockCertificate}
    (entries : ∀ entry ∈ certificate.groups, entry.2.valid context query entry.1 = true)
    (kept : List (List Value)) :
    (recordsStep context query).valid kept (certificate.recordsChoice context query kept) =
      true := by
  unfold recordsStep
  generalize query.aggregate = aggregate
  cases aggregate with
  | false => rfl
  | true =>
    show (groupRecordStep context query).validEach (queryGroups context query kept)
      ((queryGroups context query kept).map certificate.group) = true
    rw [Step.validEach_map, List.all_eq_true]
    exact fun group _ => BlockCertificate.group_valid entries group

/-- For each context and query: the form of the step of the records is the bag of the kept rows,
and the step shows the bag of the list of records.
Proof sketch: by cases on the flag of the query, each branch by definition. -/
theorem recordsStep_form_shown (context : EvalContext) (query : Query) :
    (∀ kept, (recordsStep context query).form kept = Bag.ofList kept) ∧
      ∀ outcomes, (recordsStep context query).shown outcomes = Bag.ofList outcomes := by
  unfold recordsStep
  generalize query.aggregate = aggregate
  cases aggregate <;> exact ⟨fun _ => rfl, fun _ => rfl⟩

/-- For each context, query, source rows and block certificate that is valid for them
({name}`BlockCertificate.Valid`): the meaning of the step of the records on the bag of the rows
that {lit}`WHERE` keeps ({name}`filtered`) permits the bag of the records that the evaluator gives
with the certificate ({name}`records`).
Proof sketch: each group entry of a valid certificate is valid, so the choice of the certificate
is valid ({name}`recordsChoice_valid`); soundness gives the run of that choice, which is the
records ({name}`recordsStep_run`). -/
theorem recordsStep_permits {context : EvalContext} {query : Query} {rows : List (List Value)}
    {certificate : BlockCertificate} (valid : certificate.Valid context query rows) :
    (recordsStep context query).meaning (Bag.ofList (filtered context query rows))
      (Bag.ofList (records context query (filtered context query rows) certificate)) := by
  have entries : ∀ entry ∈ certificate.groups, entry.2.valid context query entry.1 = true :=
    fun entry member =>
      (GroupCertificate.valid_iff ..).mpr (valid.1 entry member).2.2.2
  have permitted := (recordsStep_lawful context query).sound
    (recordsChoice_valid entries (filtered context query rows))
  rw [recordsStep_run, (recordsStep_form_shown ..).1, (recordsStep_form_shown ..).2]
    at permitted
  exact permitted

/-- For each context, query and list of kept rows: the sample of the step of the records is the
list of the records that the evaluator gives with the default certificate.
Proof sketch: {name}`recordsStep_run` with the default certificate, then by cases on the flag of
the query. For an aggregate query, the default choice is the choice of the default certificate;
for any other query, the step does not read its choice. -/
theorem recordsStep_sample (context : EvalContext) (query : Query) (kept : List (List Value)) :
    (recordsStep context query).sample kept = records context query kept {} := by
  rw [← recordsStep_run]
  unfold recordsStep
  generalize query.aggregate = aggregate
  cases aggregate <;> rfl

end Belay.Sqlite.Model.Resolved
