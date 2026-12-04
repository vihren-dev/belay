import Belay.Sqlite.Model.Queries.Steps.GroupBlockTests

set_option doc.verso true

/-!
# The step of one group, with the certificate of the group

{lit}`groupRecordStep context query` is the step of one group of an aggregate query. Its choice
is the certificate of the group ({name}`Belay.Sqlite.Model.Resolved.GroupCertificate`), its check
of a choice is {name}`Belay.Sqlite.Model.Resolved.GroupCertificate.valid`, and its run is the
record of the group that {lit}`Query.keepsGroup` and {lit}`Query.groupRecord` give
({lit}`Query.groupOutcome`).
Its meaning is the meaning of the composed step ({lit}`composedGroupStep`). A certificate stands
for a choice of the composed step ({lit}`GroupCertificate.stepChoice`), and a choice of the
composed step gives a certificate ({lit}`GroupCertificate.ofStepChoice`).
-/

namespace Belay.Sqlite.Model.Resolved

open Belay.Sqlite.Model.Bags Belay.Sqlite.Model.Certificates

/-- The record of a group with the certificate {lit}`choice`: its record
({name}`Query.groupRecord`) when {lit}`HAVING` keeps the group ({name}`Query.keepsGroup`), else
{lean}`(none : Option Record)`. -/
def Query.groupOutcome (context : EvalContext) (query : Query) (group : GroupRows)
    (choice : GroupCertificate) : Option Record :=
  if query.keepsGroup context group choice then some (query.groupRecord context group choice)
  else none

/-- The choice of the composed step that the certificate {lit}`choice` of a group stands for:
the choice of each call, of each result column, of each {lit}`ORDER BY` term and of
{lit}`HAVING`, read from the entries of the certificate. -/
def GroupCertificate.stepChoice (query : Query) (choice : GroupCertificate) :
    List CallChoice × ReadersChoice :=
  (query.groupCalls.map choice.call,
    ((query.columns.zipIdx.map fun column =>
        (choice.columnCall column.2, choice.columnRows.lookup column.2),
      query.orderBy.zipIdx.map fun term => choice.orderRows.lookup term.2), choice.havingRow))

/-- The call entry of a result column with its choice: the call part for an aggregate column. -/
def columnCallEntry : (Output × Nat) × ColumnChoice → Option CallChoice
  | ((.aggregate _, _), choice) => some choice.1
  | ((.scalar _, _), _) => none

/-- The row entry of a result column with its choice: the row part for a scalar column. -/
def columnRowEntry : (Output × Nat) × ColumnChoice → Option (List Value)
  | ((.scalar _, _), choice) => choice.2
  | ((.aggregate _, _), _) => none

/-- The row entry of an {lit}`ORDER BY` term with its choice: the row for an expression key. -/
def termRowEntry : (SortTerm × Nat) × Option (List Value) → Option (List Value)
  | (({ key := .expression _, .. }, _), row) => row
  | (({ key := .output _, .. }, _), _) => none

/-- The certificate of a group for the choice {lit}`choice` of the composed step: one entry for
each call, one for each column and term that reads its part of the choice, and the row of
{lit}`HAVING`. -/
def GroupCertificate.ofStepChoice (query : Query) (choice : List CallChoice × ReadersChoice) :
    GroupCertificate where
  calls := keyedEntries Prod.fst (fun entry => some entry.2) (query.groupCalls.zip choice.1)
  columns := keyedEntries (·.1.2) columnCallEntry (query.columns.zipIdx.zip choice.2.1.1)
  columnRows := keyedEntries (·.1.2) columnRowEntry (query.columns.zipIdx.zip choice.2.1.1)
  havingRow := choice.2.2
  orderRows := keyedEntries (·.1.2) termRowEntry (query.orderBy.zipIdx.zip choice.2.1.2)

/-- The step of one group of an aggregate query: its input is the list of the rows of the group,
its form is {name}`Bag.ofList`, its meaning is the meaning of {name}`composedGroupStep`, a
choice is valid when {name}`GroupCertificate.valid` is true, the default choice is
{lean}`({} : GroupCertificate)`, and its run is {name}`Query.groupOutcome`. -/
def groupRecordStep (context : EvalContext) (query : Query) :
    Step GroupRows GroupCertificate (Option Record) (Bag (List Value)) (Option Record) where
  form := Bag.ofList
  shown := id
  meaning := (composedGroupStep context query).meaning
  valid group choice := choice.valid context query group
  default _ := {}
  stepWith group choice := query.groupOutcome context group choice

/-- For each context, query, list of rows and choice of the composed step: the run of the
composed step shows the result of the readers ({name}`Query.readersOutcome`) of the runs of the
result columns, of the {lit}`ORDER BY` terms and of {lit}`HAVING`, in the context of the values
that the calls give with their choices.
Proof sketch: the definitions of the combinators, with the run of the calls in the context of the
readers. -/
theorem composedGroupStep_run (context : EvalContext) (query : Query) (rows : GroupRows)
    (calls : List CallChoice) (columns : List ColumnChoice) (terms : List (Option (List Value)))
    (having : Option (List Value)) :
    let readers := query.readersContext context
      (List.zipWith (fun call choice => call.eval context rows choice) query.groupCalls calls)
    (composedGroupStep context query).shown
        ((composedGroupStep context query).stepWith rows (calls, ((columns, terms), having))) =
      query.readersOutcome
        ((List.zipWith (fun column choice => (columnStep context query readers column).shown
            ((columnStep context query readers column).stepWith rows choice))
            query.columns.zipIdx columns,
          List.zipWith (fun term choice => (termStep context query readers term).shown
            ((termStep context query readers term).stepWith rows choice))
            query.orderBy.zipIdx terms),
          (havingStep context query readers query.having).shown
            ((havingStep context query readers query.having).stepWith rows having)) := by
  intro readers
  simp only [composedGroupStep, Step.once, Step.chain, Step.keepInput, Step.readBlock, groupBlock,
    Step.mapOut, readersParts, Step.pair, Step.all_shown_stepWith, groupCallsStep,
    List.zipWith_map_left, id]
  rfl

end Belay.Sqlite.Model.Resolved
