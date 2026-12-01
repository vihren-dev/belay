import Belay.Sqlite.Model.Queries.Steps.RecordsStepValid
import Belay.Sqlite.Model.Queries.Steps.OrderStepCompleteness
import Belay.Sqlite.Model.Queries.Steps.SourceSteps

set_option doc.verso true

/-!
# One query block as one composed step

{lit}`Query.blockStep context query` is the step of one query block from its source rows (the
rows after {lit}`FROM`) to its ranked result (ADR 0035, D4, D8): the {lit}`WHERE` step, then the
step of the records, then the tail of DISTINCT, ORDER BY, OFFSET and LIMIT. It is a chain of the
three steps, so its law comes from their laws ({lit}`Query.blockStep_lawful`), and its choice is
the tuple of their choices. A block certificate gives a choice of the block step
({lit}`BlockCertificate.blockChoice`), and the run with that choice is the run of the tail on the
records of the evaluator ({lit}`Query.blockStep_run`).
-/

namespace Belay.Sqlite.Model.Resolved

open Belay.Sqlite.Model.Bags Belay.Sqlite.Model.Certificates

/-- The choice of the step of one block: no choice for {lit}`WHERE`, the choice of the records
({name}`RecordsChoice`), and the choice of the tail (the DISTINCT arrangement and the tie
arrangements). -/
abbrev BlockChoice := (Unit × RecordsChoice) × (Option (List Record) × List (List Record))

/-- The step of one query block: {name}`whereStep`, then {name}`recordsStep`, then
{name}`Query.orderTail`. Its input is the list of the source rows, its meaning reads their bag,
and its result is the ranking of the result rows. The tail reads the {lit}`OFFSET` and
{lit}`LIMIT` fields of {lit}`query`; for a query with window parameters, use the bound query
({name}`Query.bindWindow`). -/
def Query.blockStep (context : EvalContext) (query : Query) :
    Step (List (List Value)) BlockChoice (List (List (List Value))) (Bag (List Value))
      (Ranked (List Value)) :=
  ((whereStep context query).chain (recordsStep context query)).chain query.orderTail

/-- For each context and query: the form of the step of the records is the result that the
{lit}`WHERE` step shows. Proof sketch: both are the bag of the list. -/
theorem Query.blockStep_links₁ (context : EvalContext) (query : Query) (kept : List (List Value)) :
    (recordsStep context query).form kept = (whereStep context query).shown kept :=
  (recordsStep_form_shown context query).1 kept

/-- For each query: the form of the tail is the bag of the list of records. Proof sketch: by
cases on DISTINCT, each by definition. -/
theorem Query.orderTail_form (query : Query) (found : List Record) :
    query.orderTail.form found = Bag.ofList found := by
  unfold Query.orderTail
  cases query.distinct <;> rfl

/-- For each context and query: the form of the tail is the result that the first two steps of
the block show. Proof sketch: both are the bag of the list of records. -/
theorem Query.blockStep_links₂ (context : EvalContext) (query : Query) (found : List Record) :
    query.orderTail.form found =
      ((whereStep context query).chain (recordsStep context query)).shown found := by
  rw [Query.orderTail_form]
  exact ((recordsStep_form_shown context query).2 found).symm

/-- For each context and query: the step of the block is lawful. The block needs no premise:
compound queries, derived sources and subqueries matter only where the step meets the evaluator
and the database.
Proof sketch: {name}`Step.lawful_chain` twice, with {name}`whereStep_lawful`,
{name}`recordsStep_lawful` and {name}`Query.orderTail_lawful`; the links are the bags of the
lists. -/
theorem Query.blockStep_lawful (context : EvalContext) (query : Query) :
    (query.blockStep context).Lawful :=
  Step.lawful_chain (Step.lawful_chain (whereStep_lawful context query)
    (recordsStep_lawful context query) (Query.blockStep_links₁ context query))
    query.orderTail_lawful (Query.blockStep_links₂ context query)

/-- For each context and query: the form of an input of the block step is the bag of the source
rows. Proof sketch: by definition. -/
theorem Query.blockStep_form (context : EvalContext) (query : Query) (rows : List (List Value)) :
    (query.blockStep context).form rows = Bag.ofList rows := rfl

/-- The choice of the block step that a block certificate gives for the source rows
{lit}`rows`: the certificate of each group of the kept rows
({name}`BlockCertificate.recordsChoice`), and the {lit}`distinct` and {lit}`ties` fields. -/
def BlockCertificate.blockChoice (context : EvalContext) (query : Query)
    (rows : List (List Value)) (certificate : BlockCertificate) : BlockChoice :=
  (((), certificate.recordsChoice context query (filtered context query rows)),
    (certificate.distinct, certificate.ties))

/-- For each context, query, source rows and block certificate, valid or not: the run of the
block step with the choice of the certificate is the run of the tail on the records that the
evaluator gives with the certificate ({name}`records`).
Proof sketch: the {lit}`WHERE` run is {name}`filtered`, and {name}`recordsStep_run`. -/
theorem Query.blockStep_run (context : EvalContext) (query : Query) (rows : List (List Value))
    (certificate : BlockCertificate) :
    (query.blockStep context).stepWith rows (certificate.blockChoice context query rows) =
      query.orderTail.stepWith (records context query (filtered context query rows) certificate)
        (certificate.distinct, certificate.ties) := by
  show query.orderTail.stepWith ((recordsStep context query).stepWith (filtered context query rows)
    (certificate.recordsChoice context query (filtered context query rows)))
    (certificate.distinct, certificate.ties) = _
  rw [recordsStep_run]

/-- For each context, query and source rows: the run of the block step with a choice whose records
part is {lit}`recordsChoice` and whose tail part is {lit}`tail` is the run of the tail on the run
of the records step on the kept rows. Proof sketch: by definition. -/
theorem Query.blockStep_stepWith (context : EvalContext) (query : Query)
    (rows : List (List Value)) (recordsChoice : RecordsChoice)
    (tail : Option (List Record) × List (List Record)) :
    (query.blockStep context).stepWith rows (((), recordsChoice), tail) =
      query.orderTail.stepWith
        ((recordsStep context query).stepWith (filtered context query rows) recordsChoice) tail :=
  rfl

/-- For each context, query and source rows: a choice of the block step is valid exactly when its
records part is valid on the kept rows and its tail part is valid on the run of the records.
Proof sketch: the {lit}`WHERE` step accepts each choice; the rest is the validity of a chain. -/
theorem Query.blockStep_valid_iff (context : EvalContext) (query : Query)
    (rows : List (List Value)) (choice : BlockChoice) :
    (query.blockStep context).valid rows choice = true ↔
      (recordsStep context query).valid (filtered context query rows) choice.1.2 = true ∧
        query.orderTail.valid ((recordsStep context query).stepWith
          (filtered context query rows) choice.1.2) choice.2 = true := by
  show ((true && _) && _) = true ↔ _
  rw [Bool.true_and, Bool.and_eq_true]
  rfl

/-- For each context, query, source rows and block certificate that is valid for them: the choice
of the certificate is valid for the block step.
Proof sketch: each group entry of a valid certificate is valid, so the records choice is valid
({name}`recordsChoice_valid`); its run is the records ({name}`recordsStep_run`), on which the tail
choice is valid ({name}`Query.orderTail_valid_of_valid`). -/
theorem BlockCertificate.blockChoice_valid {context : EvalContext} {query : Query}
    {rows : List (List Value)} {certificate : BlockCertificate}
    (valid : certificate.Valid context query rows) :
    (query.blockStep context).valid rows (certificate.blockChoice context query rows) = true := by
  rw [Query.blockStep_valid_iff]
  have entries : ∀ entry ∈ certificate.groups, entry.2.valid context query entry.1 = true :=
    fun entry member => (GroupCertificate.valid_iff ..).mpr (valid.1 entry member).2.2.2
  refine ⟨recordsChoice_valid entries _, ?_⟩
  show query.orderTail.valid ((recordsStep context query).stepWith _
    (certificate.recordsChoice context query _)) _ = true
  rw [recordsStep_run]
  exact query.orderTail_valid_of_valid context rows certificate valid

/-- The certainty test of the block step: the test of the records on the kept rows
({name}`recordsTest`) and the test of the tail on the sample records
({name}`Query.orderTailCertainty`), chained ({name}`CertaintyTest.chain`). -/
def Query.blockTest (context : EvalContext) (query : Query) :
    CertaintyTest (query.blockStep context) :=
  ((show CertaintyTest (whereStep context query) from CertaintyTest.det _ _ _ _).chain
      (recordsTest context query) (whereStep_lawful context query).valid_default
      (recordsStep_lawful context query) (Query.blockStep_links₁ context query)).chain
    query.orderTailCertainty
    (Step.lawful_chain (whereStep_lawful context query) (recordsStep_lawful context query)
      (Query.blockStep_links₁ context query)).valid_default
    query.orderTail_lawful (Query.blockStep_links₂ context query)

/-- For each context, query and source rows on which the test of the block is true: the meaning
of the block step on the bag of the rows permits exactly one ranking, the ranking of the sample.
Proof sketch: {name}`CertaintyTest.meaning_eq_sample` with {name}`Query.blockStep_lawful`. -/
theorem Query.blockTest_meaning {context : EvalContext} {query : Query}
    {rows : List (List Value)} (certain : (query.blockTest context).test rows = true) :
    (query.blockStep context).meaning (Bag.ofList rows) =
      pure ((query.blockStep context).shown ((query.blockStep context).sample rows)) :=
  (query.blockTest context).meaning_eq_sample (query.blockStep_lawful context) certain

end Belay.Sqlite.Model.Resolved
