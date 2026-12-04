import Belay.Sqlite.Model.Queries.Steps.GroupStepLaws
import Belay.Sqlite.Model.Queries.Steps.GroupingStep
import Belay.Sqlite.Model.Certificates.CertaintyChain
import Belay.Sqlite.Model.Bags.FilterMap

set_option doc.verso true

/-!
# The step from the kept rows of a query to its records

{lit}`recordsStep context query` takes the bag of the rows that {lit}`WHERE` keeps to the bag of
the records of the query (ADR 0035, D4). For an aggregate query, it puts the rows into groups
({lit}`groupingStep`), runs the step of a group on each group with its own certificate
({lit}`Step.each` of {lit}`groupRecordStep`) and keeps the records of the groups that {lit}`HAVING`
keeps. For any other query it is the map of the record of each row, which does not choose. Its
choice is the certificate of each group, in the order of the groups of the evaluator.
-/

namespace Belay.Sqlite.Model.Resolved

open Belay.Sqlite.Model.Bags Belay.Sqlite.Model.Certificates

/-- The record of one row of a query that is not an aggregate query: the value of each result
column over the row, an aggregate column over the row as its group, and the sort values. -/
def Query.rowRecord (context : EvalContext) (query : Query) (row : List Value) : Record :=
  let output := query.columns.map fun
    | .scalar expression => expression.eval context row
    | .aggregate aggregate => aggregate.eval context [row]
  (output, query.orderBy.map fun term => match term.key with
    | .expression expression => expression.eval context row
    | .output index => output.getD index .null)

/-- For each context, query that is not an aggregate query, list of rows and certificate: the
records of the rows are the record of each row ({name}`Query.rowRecord`).
Proof sketch: the branch of {name}`records` for a query that is not an aggregate query. -/
theorem records_of_not_aggregate {context : EvalContext} {query : Query}
    (notAggregate : query.aggregate = false) (rows : List (List Value))
    (certificate : BlockCertificate) :
    records context query rows certificate = rows.map (query.rowRecord context) := by
  simp only [records, notAggregate, Bool.false_eq_true, ↓reduceIte]
  rfl

/-- The choice of the records of a query: no choice for the groups, and the certificate of each
group in the order of the groups of the evaluator. -/
abbrev RecordsChoice := Unit × List GroupCertificate

/-- The records of an aggregate query: the groups, the step of a group on each group, and the
records of the groups that {lit}`HAVING` keeps. -/
def aggregateRecordsStep (context : EvalContext) (query : Query) :
    Step (List (List Value)) RecordsChoice (List Record) (Bag (List Value)) (Bag Record) :=
  ((groupingStep context query).chain (groupRecordStep context query).each).mapOut
    (fun outcomes => outcomes.filterMap id) Bag.ofList (Bag.filterMap id)

/-- The map of the rows of a query that is not an aggregate query to their records
({name}`Query.rowRecord`). It does not choose. -/
def rowRecordsMap (context : EvalContext) (query : Query) :
    Step (List (List Value)) Unit (List Record) (Bag (List Value)) (Bag Record) :=
  Step.det Bag.ofList Bag.ofList (fun rows => pure (rows.map (query.rowRecord context)))
    fun rows => rows.map (query.rowRecord context)

/-- For each context and query: the map of the rows to their records is lawful.
Proof sketch: {name}`Step.lawful_det`, with the map of a bag of a list ({name}`Bag.map_ofList`). -/
theorem rowRecordsMap_lawful (context : EvalContext) (query : Query) :
    (rowRecordsMap context query).Lawful :=
  (Step.lawful_det ..).mpr fun rows => by
    show pure (Bag.map _ (Bag.ofList rows)) = _
    rw [Bag.map_ofList]

/-- The records of a query that is not an aggregate query: {name}`rowRecordsMap` with the choice
of the records, which it does not read. -/
def rowRecordsStep (context : EvalContext) (query : Query) :
    Step (List (List Value)) RecordsChoice (List Record) (Bag (List Value)) (Bag Record) :=
  (rowRecordsMap context query).transport (fun _ _ => ()) fun _ _ => ((), [])

/-- The step of the records: {name}`aggregateRecordsStep` for an aggregate query, else
{name}`rowRecordsStep`. -/
def recordsStepOf (context : EvalContext) (query : Query) :
    Bool → Step (List (List Value)) RecordsChoice (List Record) (Bag (List Value)) (Bag Record)
  | true => aggregateRecordsStep context query
  | false => rowRecordsStep context query

/-- The step from the kept rows of a query to its records: {name}`recordsStepOf` of whether the
query is an aggregate query. -/
def recordsStep (context : EvalContext) (query : Query) :
    Step (List (List Value)) RecordsChoice (List Record) (Bag (List Value)) (Bag Record) :=
  recordsStepOf context query query.aggregate

/-- For each context, query and kind of query: the step of the records is lawful. Proof sketch:
the grouping step and the step of each group are lawful, and the bag of the kept records is the
bag of the records of all groups without the groups that {lit}`HAVING` removes. The map of the
rows of any other query does not choose. -/
theorem recordsStepOf_lawful (context : EvalContext) (query : Query) :
    ∀ aggregate, (recordsStepOf context query aggregate).Lawful
  | true => Step.lawful_mapOut (Step.lawful_chain (groupingStep_lawful ..)
      (Step.lawful_each (groupRecordStep_lawful ..)) fun _ => rfl) fun outcomes => by
    show Bag.ofList (outcomes.filterMap id) = Bag.filterMap id (Bag.ofList (outcomes.map id))
    rw [Bag.filterMap_ofList, List.map_id]
  | false => by
    show (rowRecordsStep context query).Lawful
    exact Step.lawful_transport (rowRecordsMap_lawful ..) fun _ _ _ => rfl

/-- For each context and query: the step of the records is lawful.
Proof sketch: {name}`recordsStepOf_lawful` at the flag of the query. -/
theorem recordsStep_lawful (context : EvalContext) (query : Query) :
    (recordsStep context query).Lawful :=
  recordsStepOf_lawful context query query.aggregate

/-- The certainty test of the step of the records by the kind of the query: for an aggregate
query, true when the test of the step of a group ({name}`groupRecordTest`) is true on each group;
always true for any other query. -/
def recordsTestCases (context : EvalContext) (query : Query) :
    ∀ aggregate, CertaintyTest (recordsStepOf context query aggregate)
  | true => (show CertaintyTest
        ((groupingStep context query).chain (groupRecordStep context query).each) from
      (CertaintyTest.det _ _ _ _).chain (groupRecordTest context query).each (fun _ => rfl)
        (Step.lawful_each (groupRecordStep_lawful ..)) fun _ => rfl).mapOut fun outcomes => by
    show Bag.ofList (outcomes.filterMap id) = Bag.filterMap id (Bag.ofList (outcomes.map id))
    rw [Bag.filterMap_ofList, List.map_id]
  | false => show CertaintyTest (rowRecordsStep context query) from
    (show CertaintyTest (rowRecordsMap context query) from CertaintyTest.det _ _ _ _).transport
      (fun _ _ => ()) fun _ _ => ((), [])

/-- The certainty test of the step of the records: {name}`recordsTestCases`, whose decision is
{name}`recordsCertainOf`. -/
def recordsTestOf (context : EvalContext) (query : Query) (aggregate : Bool) :
    CertaintyTest (recordsStepOf context query aggregate) :=
  (recordsTestCases context query aggregate).withTest (recordsCertainOf context query aggregate)
    fun _ => by cases aggregate <;> rfl

/-- The certainty test of the step of the records of the query: {name}`recordsTestOf`. Its
decision is {name}`recordsCertain`. -/
def recordsTest (context : EvalContext) (query : Query) :
    CertaintyTest (recordsStep context query) :=
  recordsTestOf context query query.aggregate

/-- The choice of the records step that a block certificate gives for the kept rows
{lit}`kept`: the certificate of each group of the evaluator ({name}`BlockCertificate.group`). -/
def BlockCertificate.recordsChoice (context : EvalContext) (query : Query)
    (certificate : BlockCertificate) (kept : List (List Value)) : RecordsChoice :=
  ((), (queryGroups context query kept).map certificate.group)

/-- For each context, query, list of kept rows and block certificate: the run of the step of the
records with the choice of the certificate is the list of the records that the evaluator gives
with the certificate ({name}`records`), in the order of the evaluator. The theorem needs no
validity of the certificate.
Proof sketch: for an aggregate query, the run of each group with its certificate is the outcome
of the group in {name}`records`; for any other query, {name}`records_of_not_aggregate`. -/
theorem recordsStep_run (context : EvalContext) (query : Query) (kept : List (List Value))
    (certificate : BlockCertificate) :
    (recordsStep context query).stepWith kept (certificate.recordsChoice context query kept) =
      records context query kept certificate := by
  unfold recordsStep
  cases aggregate : query.aggregate with
  | false => exact (records_of_not_aggregate aggregate kept certificate).symm
  | true =>
    show (List.zipWith (groupRecordStep context query).stepWith (queryGroups context query kept)
      ((queryGroups context query kept).map certificate.group)).filterMap id = _
    rw [List.zipWith_map_right, List.zipWith_self, List.filterMap_map]
    simp only [records, aggregate, ↓reduceIte]
    rfl

end Belay.Sqlite.Model.Resolved
