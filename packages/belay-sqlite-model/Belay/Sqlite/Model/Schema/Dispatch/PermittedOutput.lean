import Belay.Sqlite.Model.Queries.Steps.ReadinessLaws
import Belay.Sqlite.Model.Queries.Steps.BlockListing
import Belay.Sqlite.Model.Schema.Dispatch.SourceAgreement

set_option doc.verso true

/-! The producer of the output {lit}`Output.permitted` (ADR 0035, D9): a query that the meaning
covers, that the readiness check says no certificate fails, and whose results the model does not
list, gives the canonical result of the default run as a sample. The laws show that the meaning
permits the sample, and that a listable or uncovered query gives no sample. -/

namespace Belay.Sqlite.Model

open Belay.Sqlite.Model.Bags

/-- Whether the meaning of one query block covers a query statement at this revision (ADR 0035,
D11, slice 2): the statement has no subqueries, its query is not compound, and no source of the
query is a derived source. -/
def Resolved.Query.coveredWith (query : Resolved.Query) (subqueries : List Resolved.Query) : Bool :=
  subqueries.isEmpty && query.compound.isNone && query.sources.all (!·.source.isSubquery)

/-- The one permitted result of a query statement whose results the model does not list (ADR 0035,
D9), in the context of the statement ({name}`Resolved.statementContext`): the canonical form
({name}`Bags.Ranked.canon`) of the ranked result of the run with the default certificate
({name}`Resolved.Query.rankedRunIn`), when
- the meaning covers the statement ({name}`Resolved.Query.coveredWith`),
- the readiness check ({name}`Resolved.Query.readiness`) gives
  {name}`Resolved.Readiness.noneFails`, and
- the query is not listable ({name}`Resolved.Query.listable`).

Else {lean}`(none : Option (Ranked (List Value)))`, and the output of the statement is the output
of its listed results. For example, {lit}`SELECT group_concat(c) FROM t` over two rows gives the
concatenation in scan order, and the meaning also permits the other order. -/
def Resolved.Query.permittedOn (query : Resolved.Query) (clock : Int) (counters : Counters)
    (parameters : List Value) (database : Database) (subqueries : List Resolved.Query)
    (initial : Option Database := none) : Option (Ranked (List Value)) :=
  let context := Resolved.statementContext clock counters parameters database subqueries initial
  if query.coveredWith subqueries && query.readiness context database initial == .noneFails &&
      !query.listable context database initial then
    some (query.rankedRunIn context database initial {}).canon
  else none

/-- The sample of a permitted output is permitted (ADR 0035, D9): for each query, clock value,
counters, values, database, subqueries, initial database and ranked result {lit}`sample` that
{name}`Resolved.Query.permittedOn` gives, the meaning of the query in the context of the statement
({name}`Resolved.Query.meaning`) permits a result whose canonical form is {lit}`sample`.
Proof sketch: the default certificate is valid, and the readiness check says that it does not
fail ({name}`Resolved.Query.certificateFails_of_noneFails`), so soundness
({name}`Resolved.Query.sound`) gives its ranked result. -/
theorem Resolved.Query.permittedOn_sound {query : Resolved.Query} {clock : Int}
    {counters : Counters} {parameters : List Value} {database : Database}
    {subqueries : List Resolved.Query} {initial : Option Database} {sample : Ranked (List Value)}
    (found :
      query.permittedOn clock counters parameters database subqueries initial = some sample) :
    ∃ permitted, query.meaning
        (Resolved.statementContext clock counters parameters database subqueries initial)
        database initial permitted ∧ permitted.canon = sample := by
  unfold Resolved.Query.permittedOn at found
  dsimp only at found
  split at found
  · rename_i chosen
    cases found
    simp only [Resolved.Query.coveredWith, Bool.and_eq_true, Option.isNone_iff_eq_none,
      beq_iff_eq] at chosen
    obtain ⟨⟨⟨⟨_, simple⟩, plain⟩, ready⟩, _⟩ := chosen
    have valid : Resolved.BlockCertificate.ValidIn
        (Resolved.statementContext clock counters parameters database subqueries initial) query
        database initial {} :=
      fun source _ => Resolved.BlockCertificate.valid_default _ query source.rows
    exact ⟨_, Resolved.Query.sound simple plain {} valid
      (Resolved.Query.certificateFails_of_noneFails ready {} valid), rfl⟩
  · cases found

/-- For each query statement whose query is listable ({name}`Resolved.Query.listable`) in the
context of the statement: {name}`Resolved.Query.permittedOn` gives
{lean}`(none : Option (Ranked (List Value)))`. -/
theorem Resolved.Query.permittedOn_of_listable {query : Resolved.Query} {clock : Int}
    {counters : Counters} {parameters : List Value} {database : Database}
    {subqueries : List Resolved.Query} {initial : Option Database}
    (listable : query.listable
      (Resolved.statementContext clock counters parameters database subqueries initial)
      database initial = true) :
    query.permittedOn clock counters parameters database subqueries initial = none := by
  simp [Resolved.Query.permittedOn, listable]

/-- For each query statement that the meaning does not cover ({name}`Resolved.Query.coveredWith` is
false), for example a compound query: {name}`Resolved.Query.permittedOn` gives
{lean}`(none : Option (Ranked (List Value)))`. -/
theorem Resolved.Query.permittedOn_of_not_covered {query : Resolved.Query} {clock : Int}
    {counters : Counters} {parameters : List Value} {database : Database}
    {subqueries : List Resolved.Query} {initial : Option Database}
    (uncovered : query.coveredWith subqueries = false) :
    query.permittedOn clock counters parameters database subqueries initial = none := by
  simp [Resolved.Query.permittedOn, uncovered]

/-- For each context and query that is not an aggregate query ({name}`Resolved.Query.aggregate`
is false), and each list of source rows: the certainty test of the records step
({name}`Resolved.recordsTest`) is true on the rows. Proof sketch: with the aggregate flag
false, the records step is the step without choice, whose certainty test is true. -/
theorem Resolved.recordsTest_test_of_not_aggregate {context : Resolved.EvalContext}
    {query : Resolved.Query} (aggregate : query.aggregate = false) (rows : List (List Value)) :
    (Resolved.recordsTest context query).test rows = true := by
  unfold Resolved.recordsTest Resolved.recordsStep
  revert aggregate
  generalize query.aggregate = flag
  intro aggregate
  subst aggregate
  rfl

/-- For each context, query that is not an aggregate query and has no {lit}`DISTINCT`, and each
list of source rows: the query is listable on the rows ({name}`Resolved.Query.listableOn`).
Proof sketch: the records step and the {lit}`DISTINCT` step of such a query do not choose. -/
theorem Resolved.Query.listableOn_of_plain {context : Resolved.EvalContext} {query : Resolved.Query}
    (aggregate : query.aggregate = false) (distinct : query.distinct = none)
    (rows : List (List Value)) : query.listableOn context rows = true := by
  simp only [Resolved.Query.listableOn, Resolved.Query.headTest, Certificates.CertaintyTest.chain,
    Certificates.CertaintyTest.det, Resolved.recordsTest_test_of_not_aggregate aggregate,
    Bool.true_and]
  have plain : Option.map Resolved.sameRecord query.distinct = none := by rw [distinct]; rfl
  revert plain
  generalize Option.map Resolved.sameRecord query.distinct = same
  intro plain
  subst plain
  rfl

/-- For each query statement whose query is not an aggregate query and has no {lit}`DISTINCT`:
{name}`Resolved.Query.permittedOn` gives {lean}`(none : Option (Ranked (List Value)))`.
Proof sketch: with source rows the query is listable
({name}`Resolved.Query.listableOn_of_plain`); without source rows the readiness check refuses. -/
theorem Resolved.Query.permittedOn_of_plain {query : Resolved.Query} {clock : Int}
    {counters : Counters} {parameters : List Value} {database : Database}
    {subqueries : List Resolved.Query} {initial : Option Database}
    (aggregate : query.aggregate = false) (distinct : query.distinct = none) :
    query.permittedOn clock counters parameters database subqueries initial = none := by
  unfold Resolved.Query.permittedOn Resolved.Query.readiness Resolved.Query.listable
  dsimp only
  cases found : query.source
      (Resolved.statementContext clock counters parameters database subqueries initial) database
        initial with
  | none => simp
  | some source => simp [Resolved.Query.listableOn_of_plain aggregate distinct]

/-- For each query statement on which the readiness check ({name}`Resolved.Query.readiness`) in
the context of the statement does not give {name}`Resolved.Readiness.noneFails`:
{name}`Resolved.Query.permittedOn` gives {lean}`(none : Option (Ranked (List Value)))`. -/
theorem Resolved.Query.permittedOn_of_not_noneFails {query : Resolved.Query} {clock : Int}
    {counters : Counters} {parameters : List Value} {database : Database}
    {subqueries : List Resolved.Query} {initial : Option Database}
    (failing : query.readiness
      (Resolved.statementContext clock counters parameters database subqueries initial)
      database initial ≠ .noneFails) :
    query.permittedOn clock counters parameters database subqueries initial = none := by
  simp [Resolved.Query.permittedOn, failing]

/-- For each query, clock value, counters, values, two databases, subqueries and two optional
initial databases: if the query and each subquery agree on their sources
({name}`Resolved.Query.Agrees`), {name}`Resolved.Query.permittedOn` gives the same answer on both.
Proof sketch: the context ({name}`Resolved.statementContext_agrees`) and the source rows
({name}`Resolved.Query.source_agrees`) are the same, and nothing else reads the databases. -/
theorem Resolved.Query.permittedOn_agrees (query : Resolved.Query) (clock : Int)
    (counters : Counters) (parameters : List Value) (first second : Database)
    (subqueries : List Resolved.Query) (before after : Option Database)
    (own : Resolved.Query.Agrees first second before after query)
    (nested : ∀ other ∈ subqueries, Resolved.Query.Agrees first second before after other) :
    query.permittedOn clock counters parameters first subqueries before =
      query.permittedOn clock counters parameters second subqueries after := by
  unfold Resolved.Query.permittedOn Resolved.Query.readiness Resolved.Query.listable
    Resolved.Query.rankedRunIn
  simp only [Resolved.statementContext_agrees clock counters parameters first second subqueries
    before after nested, Resolved.Query.source_agrees _ first second before after query own]

end Belay.Sqlite.Model
