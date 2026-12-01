import Belay.Sqlite.Model.Queries.Steps.BlockListing
import Belay.Sqlite.Model.Queries.Evaluation.ExceptCombineLaws
import Belay.Sqlite.Model.Queries.Steps.MeaningAggregateRules

set_option doc.verso true

/-!
# The DISTINCT test of the evaluator, listable blocks and the listing law over a database

For a query that is not compound and whose window binds ({lit}`Query.bindWindow`) to a query
{lit}`bound`, the readers that the meaning does not cover read the DISTINCT test of {lit}`bound`
({lit}`Query.distinctRecordsCertain`, through {lit}`Query.distinctSettled`): when the kept records
can depend on the plan, they refuse the run. The test is the certainty test of the DISTINCT step
of the block on the records of the evaluator ({lit}`Query.distinctRecordsCertain_eq_test`), so a
block is listable ({lit}`Query.listableOn`) when its window keeps no row, or when the test of its
records and this test are true ({lit}`Query.listableOn_eq`). The listing law over a database
({lit}`Query.mem_possibleResults_iff_meaning`) reads the meaning of a block over the database.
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
({name}`Query.listableOn`) exactly when its window keeps no row ({name}`Query.windowEmpty`), or the
test of the first two steps of the block ({name}`Query.headTest`) and the DISTINCT test of the
evaluator ({name}`Query.distinctRecordsCertain`) are true. Proof sketch: the sample of the first two
steps is the records of the evaluator ({name}`Query.headStep_sample`), and
{name}`Query.distinctRecordsCertain_eq_test`. -/
theorem Query.listableOn_eq (context : EvalContext) (query : Query) (rows : List (List Value)) :
    query.listableOn context rows = (query.windowEmpty context ||
      ((query.headTest context).test rows && query.distinctRecordsCertain context rows)) := by
  rw [Query.listableOn, Query.headStep_sample, Query.distinctRecordsCertain_eq_test]

/-- The listing law over a database (ADR 0035, D9): for each context, query that is not compound
and has no derived source, database, initial database, source rows {lit}`source` that
{name}`Query.source` gives, query {lit}`bound` that {name}`Query.bindWindow` gives with the values
of the context, and ranked result {lit}`result`, if the query is listable over the database
({name}`Query.listable`): {lit}`result` is in the list of the results of {lit}`bound` on the
source rows ({name}`Query.possibleResults`) exactly when the meaning of the query over the
database ({name}`Query.meaning`) permits a result whose canonical form is {lit}`result`.
Proof sketch: the meaning is the meaning on the bag of the source rows ({name}`Query.meaning_iff`),
and {name}`Query.mem_possibleResults_iff_meaningOn`. -/
theorem Query.mem_possibleResults_iff_meaning {context : EvalContext} {query bound : Query}
    {database : Database} {initial : Option Database} (simple : query.compound = none)
    (plain : query.sources.all (!·.source.isSubquery) = true) {source : SourceRows}
    (found : query.source context database initial = some source)
    (bound_found : query.bindWindow context.parameters = some bound)
    (listable : query.listable context database initial = true) (result : Ranked (List Value)) :
    result ∈ bound.possibleResults context source.rows ↔
      ∃ permitted, query.meaning context database initial permitted ∧
        permitted.canon = result := by
  rw [Query.listable, found] at listable
  rw [Query.mem_possibleResults_iff_meaningOn simple bound_found listable]
  simp only [Query.meaning_iff plain found]

end Belay.Sqlite.Model.Resolved
