import Belay.Sqlite.Model.Queries.Steps.BlockLaws
import Belay.Sqlite.Model.Certificates.OrderTailListing

set_option doc.verso true

/-!
# Listable query blocks and the listing law

A query block is *listable* on its source rows ({lit}`Query.listableOn`, ADR 0035, D9) when the
certainty test of each step that chooses holds, except the window of OFFSET and LIMIT and the tie
groups: the test of the records ({lit}`recordsTest`) and the test of DISTINCT. Then only the
window chooses. For a listable query that is not compound and whose window binds
({lit}`Query.bindWindow`) to a query {lit}`bound`, the list of the results that the evaluator
enumerates for {lit}`bound` ({lit}`Query.possibleResults`) is exactly the canonical forms of the
results that the meaning permits ({lit}`Query.mem_possibleResults_iff_meaningOn`). When the window
does not bind, the meaning permits no result, and the law says nothing. The test of the whole block
({lit}`Query.blockTest`) implies that the block is listable ({lit}`Query.listableOn_of_blockTest`).
The test can be conservative: a block whose results depend on no choice can be not listable.
-/

namespace Belay.Sqlite.Model.Resolved

open Belay.Sqlite.Model.Bags Belay.Sqlite.Model.Certificates

/-- The first two steps of a block: the {lit}`WHERE` step and then the step of the records. -/
abbrev Query.headStep (context : EvalContext) (query : Query) :
    Step (List (List Value)) (Unit × RecordsChoice) (List Record) (Bag (List Value)) (Bag Record) :=
  (whereStep context query).chain (recordsStep context query)

/-- The certainty test of the first two steps of a block: the {lit}`WHERE` step does not choose,
and the test of the records ({name}`recordsTest`) on the kept rows, chained
({name}`CertaintyTest.chain`). It is the first part of the test of the block
({name}`Query.blockTest`). -/
def Query.headTest (context : EvalContext) (query : Query) :
    CertaintyTest (query.headStep context) :=
  (show CertaintyTest (whereStep context query) from CertaintyTest.det _ _ _ _).chain
    (recordsTest context query) (whereStep_lawful context query).valid_default
    (recordsStep_lawful context query) (Query.blockStep_links₁ context query)

/-- For each context, query and source rows: the sample of the first two steps of the block is
the list of the records that the evaluator gives with the default certificate on the kept rows.
Proof sketch: the {lit}`WHERE` run is {name}`filtered`, and {name}`recordsStep_sample`. -/
theorem Query.headStep_sample (context : EvalContext) (query : Query) (rows : List (List Value)) :
    (query.headStep context).sample rows = records context query (filtered context query rows) {} :=
  recordsStep_sample context query (filtered context query rows)

/-- Whether a query block is listable on the source rows {lit}`rows` (ADR 0035, D9): the test of
the records is true ({name}`Query.headTest`), and the test of the DISTINCT step
({name}`CertaintyTest.distinctOr`) is true on the sample records. The window of OFFSET and LIMIT
and the tie groups are not tested, and the test reads no field of the window, so a query and the
query with its window bound ({name}`Query.bindWindow`) are listable on the same rows. For a
compound query, the test reads only the fields of the block. -/
def Query.listableOn (context : EvalContext) (query : Query) (rows : List (List Value)) : Bool :=
  (query.headTest context).test rows &&
    (CertaintyTest.distinctOr (query.distinct.map sameRecord)).test
      ((query.headStep context).sample rows)

/-- For each context, query and source rows: the test of the block is the test of the first two
steps and the test of the tail on their sample. Proof sketch: by definition of the chain. -/
theorem Query.blockTest_test (context : EvalContext) (query : Query) (rows : List (List Value)) :
    (query.blockTest context).test rows = ((query.headTest context).test rows &&
      query.orderTailCertainty.test ((query.headStep context).sample rows)) := rfl

/-- For each context, query and source rows: if the test of the block ({name}`Query.blockTest`)
is true on the rows, then the block is listable on them. The converse does not hold: the test of
the block also tests the window.
Proof sketch: the test of the tail is the test of DISTINCT and the test of the window
({name}`CertaintyTest.orderTail_test`). -/
theorem Query.listableOn_of_blockTest {context : EvalContext} {query : Query}
    {rows : List (List Value)} (certain : (query.blockTest context).test rows = true) :
    query.listableOn context rows = true := by
  rw [Query.blockTest_test, Query.orderTailCertainty, CertaintyTest.orderTail_test] at certain
  simp only [Bool.and_eq_true] at certain
  exact Bool.and_eq_true_iff.mpr ⟨certain.1, certain.2.1⟩

/-- For each list of values, query, query {lit}`bound` that {name}`Query.bindWindow` gives for it,
context and source rows: {lit}`bound` is listable on the rows exactly when the query is.
Proof sketch: {lit}`bound` is the query with other window fields ({name}`Query.bindWindow_some`),
which the test does not read. -/
theorem Query.listableOn_bound {parameters : List Value} {query bound : Query}
    (found : query.bindWindow parameters = some bound) (context : EvalContext)
    (rows : List (List Value)) : bound.listableOn context rows = query.listableOn context rows := by
  obtain ⟨limit, offset, rfl⟩ := Query.bindWindow_some _ query bound found
  rfl

/-- For each context, query that is not compound, and source rows on which the query is listable
({name}`Query.listableOn`): the meaning of the block step on the bag of the rows is the window of
OFFSET and LIMIT over the tie groups of the records of the evaluator ({name}`Query.uniqueRecords`
with the default certificate, in the order of {name}`Query.recordOrder`), each group the bag of
its result rows.
Proof sketch: the first two steps are certain, so they permit only the bag of their sample
({name}`CertaintyTest.meaning_eq_sample`); the tail on a certain DISTINCT is the window of the tie
groups ({name}`Step.orderTail_meaning_of_test`), and its DISTINCT sample is the records of the
evaluator ({name}`Query.uniqueRecords_eq`). -/
theorem Query.blockStep_meaning_of_listable {context : EvalContext} {query : Query}
    {rows : List (List Value)} (simple : query.compound = none)
    (listable : query.listableOn context rows = true) :
    (query.blockStep context).meaning (Bag.ofList rows) =
      Ranked.window query.offset query.limit
        ((query.tieGroupRows context rows).map Bag.ofList) := by
  obtain ⟨head, distinct⟩ := Bool.and_eq_true_iff.mp listable
  have first := (query.headTest context).meaning_eq_sample
    (Step.lawful_chain (whereStep_lawful context query) (recordsStep_lawful context query)
      (Query.blockStep_links₁ context query)) head
  rw [show (query.headStep context).form rows = Bag.ofList rows from rfl,
    show (query.headStep context).shown ((query.headStep context).sample rows) =
      Bag.ofList ((query.headStep context).sample rows) from
      (recordsStep_form_shown context query).2 _] at first
  show (query.headStep context).meaning (Bag.ofList rows) >>= query.orderTail.meaning = _
  rw [first, pure_bind, Query.orderTail,
    Step.orderTail_meaning_of_test _ query.recordOrder_total query.recordOrder_trans _ _ _ distinct,
    Query.tieGroupRows, List.map_map, Query.uniqueRecords_eq context query rows {} simple,
    Query.headStep_sample]
  have unarranged : (Step.distinctOr (query.distinct.map sameRecord)).sample
      (records context query (filtered context query rows) {}) =
      (Step.distinctOr (query.distinct.map sameRecord)).stepWith
        (records context query (filtered context query rows) {}) none := by
    cases query.distinct <;> rfl
  rw [unarranged]
  rfl

/-- The listing law over source rows (ADR 0035, D9): for each context, query that is not compound,
source rows on which the query is listable ({name}`Query.listableOn`), and ranked result
{lit}`result`: {lit}`result` is in the list of the results of the evaluator
({name}`Query.possibleResults`) exactly when the meaning of the block step on the bag of the rows
permits a result whose canonical form ({name}`Ranked.canon`) is {lit}`result`.
Proof sketch: the meaning is the window of the tie groups
({name}`Query.blockStep_meaning_of_listable`), and the list of the window results over these
groups permits exactly the results of that window ({name}`Ranked.mem_windowResults`). -/
theorem Query.mem_possibleResults_iff_blockStep {context : EvalContext} {query : Query}
    {rows : List (List Value)} (simple : query.compound = none)
    (listable : query.listableOn context rows = true) (result : Ranked (List Value)) :
    result ∈ query.possibleResults context rows ↔
      ∃ permitted, (query.blockStep context).meaning (Bag.ofList rows) permitted ∧
        permitted.canon = result := by
  rw [Query.blockStep_meaning_of_listable simple listable, Query.possibleResults, List.mem_map]
  simp only [Ranked.mem_windowResults]

/-- The listing law with the window bound (ADR 0035, D9): for each context, query that is not
compound, query {lit}`bound` that {name}`Query.bindWindow` gives for it with the values of the
context, source rows on which the query is listable, and ranked result {lit}`result`:
{lit}`result` is in the list of the results of {lit}`bound` ({name}`Query.possibleResults`)
exactly when the meaning of the query on the bag of the rows ({name}`Query.meaningOn`) permits a
result whose canonical form is {lit}`result`.
Proof sketch: the meaning reads the block step of {lit}`bound`, and {lit}`bound` is listable
({name}`Query.listableOn_bound`); then {name}`Query.mem_possibleResults_iff_blockStep`. -/
theorem Query.mem_possibleResults_iff_meaningOn {context : EvalContext} {query bound : Query}
    {rows : List (List Value)} (simple : query.compound = none)
    (found : query.bindWindow context.parameters = some bound)
    (listable : query.listableOn context rows = true) (result : Ranked (List Value)) :
    result ∈ bound.possibleResults context rows ↔
      ∃ permitted, query.meaningOn context (Bag.ofList rows) permitted ∧
        permitted.canon = result := by
  rw [Query.mem_possibleResults_iff_blockStep (Query.bound_simple found simple)
    ((Query.listableOn_bound found context rows).trans listable)]
  simp only [Query.meaningOn, found, Option.some.injEq, exists_eq_left']

/-- Whether a query block is listable over a database: it is listable on the source rows that
{name}`Query.source` gives ({name}`Query.listableOn`). It is {lean}`false` when
{name}`Query.source` gives {lean}`(none : Option SourceRows)`. {lit}`initial` is the database
that the sources of the initial origin read; use {lean}`(none : Option Database)` outside a
two-state observation. -/
def Query.listable (context : EvalContext) (query : Query) (database : Database)
    (initial : Option Database := none) : Bool :=
  match query.source context database initial with
  | some source => query.listableOn context source.rows
  | none => false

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
