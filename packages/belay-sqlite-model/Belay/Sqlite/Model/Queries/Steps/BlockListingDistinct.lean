import Belay.Sqlite.Model.Queries.Steps.BlockListing
import Belay.Sqlite.Model.Queries.Evaluation.ExceptCombineLaws
import Belay.Sqlite.Model.Queries.Steps.MeaningAggregateRules

set_option doc.verso true

/-!
# The DISTINCT test of the evaluator and listable blocks

For a query that is not compound and whose window binds ({lit}`Query.bindWindow`) to a query
{lit}`bound`, the evaluator ({lit}`Query.run`) reads the DISTINCT test of {lit}`bound`
({lit}`Query.distinctRecordsCertain`): when the kept records can depend on the plan, it gives the
fault {lit}`Fault.may`, unless it gives {lit}`Fault.must` because {lit}`bound` certainly fails
({lit}`Query.mustFail`). A compound query and a window that does not bind do not read the test.
The test is the certainty test of the DISTINCT step of the block on the records of the evaluator
({lit}`Query.distinctRecordsCertain_eq_test`). So for a listable block ({lit}`Query.listableOn`)
the test is true ({lit}`Query.distinctRecordsCertain_of_listableOn`). The bound query is listable
on the same rows ({lit}`Query.listableOn_bound`), so DISTINCT is not a cause of {lit}`Fault.may`.
-/

namespace Belay.Sqlite.Model.Resolved

open Belay.Sqlite.Model.Bags Belay.Sqlite.Model.Certificates

/-- For each collations and list of records {lit}`l`: the DISTINCT test of the records
({name}`Step.classesSingle` under {name}`sameRecord`) is true exactly when each two records of
{lit}`l` whose result rows compare equal ({name}`sameOutput`) are equal, with their sort values.
Proof sketch: {name}`Step.classesSingle_iff`, because each row compares equal to itself
({name}`sameOutput_self`). -/
theorem classesSingle_sameRecord_iff (collations : List Collation) (l : List Record) :
    Step.classesSingle (sameRecord collations) l = true ↔
      ∀ a ∈ l, ∀ b ∈ l, sameRecord collations a b = true → a = b :=
  Step.classesSingle_iff (fun record => sameOutput_self collations record.1) l

/-- For each context, query and source rows: the DISTINCT test of the evaluator
({name}`Query.distinctRecordsCertain`) is the certainty test of the DISTINCT step of the block
({name}`CertaintyTest.distinctOr` under {name}`sameRecord`) on the records of the rows that
{lit}`WHERE` keeps, with the default certificate. Proof sketch: by cases on {lit}`DISTINCT`. -/
theorem Query.distinctRecordsCertain_eq_test (context : EvalContext) (query : Query)
    (rows : List (List Value)) :
    query.distinctRecordsCertain context rows =
      (CertaintyTest.distinctOr (query.distinct.map sameRecord)).test
        (records context query (filtered context query rows)) := by
  unfold Query.distinctRecordsCertain
  cases query.distinct <;> rfl

/-- For each context, query and source rows: the query is listable on the rows
({name}`Query.listableOn`) exactly when the test of the first two steps of the block
({name}`Query.headTest`) and the DISTINCT test of the evaluator
({name}`Query.distinctRecordsCertain`) are true. Proof sketch: the sample of the first two steps
is the records of the evaluator ({name}`Query.headStep_sample`), and
{name}`Query.distinctRecordsCertain_eq_test`. -/
theorem Query.listableOn_eq (context : EvalContext) (query : Query) (rows : List (List Value)) :
    query.listableOn context rows =
      ((query.headTest context).test rows && query.distinctRecordsCertain context rows) := by
  rw [Query.listableOn, Query.headStep_sample, Query.distinctRecordsCertain_eq_test]

/-- For each context, query and source rows on which the query is listable
({name}`Query.listableOn`): the DISTINCT test of the evaluator
({name}`Query.distinctRecordsCertain`) is true, so the evaluator gives no {lit}`Fault.may` for
DISTINCT. Proof sketch: {name}`Query.listableOn_eq`. -/
theorem Query.distinctRecordsCertain_of_listableOn {context : EvalContext} {query : Query}
    {rows : List (List Value)} (listable : query.listableOn context rows = true) :
    query.distinctRecordsCertain context rows = true := by
  rw [Query.listableOn_eq] at listable
  exact (Bool.and_eq_true_iff.mp listable).2

end Belay.Sqlite.Model.Resolved
