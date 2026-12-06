import Belay.Sqlite.Model.Queries.Steps.NestedLeaf
import Belay.Sqlite.Model.Schema.Dispatch.PermittedRun
import Belay.Sqlite.Model.Queries.Steps.ReadinessLaws
import Belay.Sqlite.Model.Queries.Steps.NestedReadinessLaws
import Belay.Sqlite.Model.Queries.Steps.BlockListing
import Belay.Sqlite.Model.Schema.Dispatch.NestedAgreement
set_option doc.verso true
/-! The producer of the output {lit}`Output.permitted` (ADR 0035, D9): a query that the meaning
covers, that the readiness check says no certificate fails, and whose results the model does not
list, gives the canonical result of the default run as a sample. The laws show that the meaning
permits the sample, and that a listable or uncovered query gives no sample. -/
namespace Belay.Sqlite.Model
open Belay.Sqlite.Model.Bags
/-- If a block over base sources has a clean expression list and the readiness check says
all choices succeed, its source exists and the meaning permits its default ranking.
The readiness law supplies the bound window. Apply block soundness on those source rows. -/
theorem Resolved.Query.meaning_of_noneFails {context : Resolved.EvalContext}
    {query : Resolved.Query} {database : Database} {initial : Option Database}
    {subs : List Resolved.Query} (simple : query.compound = none)
    (base : query.sources.all (!·.source.isSubquery) = true)
    (clean : (query :: subs).all Resolved.Query.withoutExpressionSubqueries = true)
    (ready : query.readiness context database initial = .noneFails) :
    ∃ src, query.source context database initial = some src ∧
      query.meaning context database initial subs (query.rankedRun context src.rows {}) := by
  obtain ⟨src, found, _, good⟩ := query.sourceRuns_of_noneFails ready
  have v := Resolved.BlockCertificate.valid_default context query src.rows
  exact ⟨src, found, (Resolved.Query.meaning_iff simple base clean found _).mpr
    (Resolved.Query.meaningOn_rankedRun simple
      (Resolved.Query.binds_of_run context _ {} simple (good {} v).2.2) v)⟩

/-- A permitted output has the canonical form of a ranking of the query when an empty list
of resolved queries implies an expression-free root. The output requires an empty list and
readiness for every certificate. The default block law then gives its ranking. -/
theorem Resolved.Query.permittedOn_sound {query : Resolved.Query} {clock : Int}
    {counters : Counters} {parameters : List Value} {database : Database}
    {subqueries : List Resolved.Query} {initial : Option Database} {sample : Ranked (List Value)}
    (linked : subqueries = [] → query.withoutExpressionSubqueries = true)
    (found :
      query.permittedOn clock counters parameters database subqueries initial = some sample) :
    ∃ permitted, query.meaning
        (Resolved.statementContext clock counters parameters database subqueries initial)
        database initial subqueries permitted ∧ permitted.canon = sample := by
  unfold Resolved.Query.permittedOn at found
  dsimp only at found
  generalize answer : query.nestedAnswer subqueries
    (Resolved.statementContext clock counters parameters database subqueries initial) database
    initial (query.runOn clock counters parameters database subqueries initial) = chosen at found
  cases chosen with
  | none =>
    dsimp only at found
    split at found
    · rename_i chosen
      simp only [Resolved.Query.coveredWith, Bool.and_eq_true, Option.isNone_iff_eq_none,
        List.isEmpty_iff, beq_iff_eq] at chosen
      obtain ⟨⟨⟨⟨rfl, simple⟩, base⟩, ready⟩, _⟩ := chosen
      obtain ⟨src, h, permits⟩ := Resolved.Query.meaning_of_noneFails (subs := []) simple base
        (by simp [linked rfl]) ready
      obtain ⟨other, ho, same⟩ := Option.map_eq_some_iff.mp found
      have eqSrc : src = other := Option.some.inj (h.symm.trans ho)
      exact ⟨_, permits, eqSrc ▸ same⟩
    · cases found

  | some a =>
    cases a <;> try contradiction
    rename_i r ranking
    cases ranking <;> try contradiction
    cases found
    unfold Resolved.Query.nestedAnswer at answer
    obtain ⟨_, _, link⟩ := Option.bind_eq_some_iff.mp answer
    obtain ⟨root, linkedRoot, step⟩ := Option.bind_eq_some_iff.mp link
    obtain ⟨ending, ready, step⟩ := Option.bind_eq_some_iff.mp step
    split at step
    · cases step
    obtain ⟨_, _, step⟩ := Option.bind_eq_some_iff.mp step
    obtain ⟨_, _, step⟩ := Option.bind_eq_some_iff.mp step
    cases ending <;> try (solve | cases step)
    obtain ⟨result, ran, equal⟩ := Option.bind_eq_some_iff.mp step
    have eqR : result = r := by injection equal with eq; injection eq
    subst result
    have valid := (Resolved.Occurrences.valid_iff ..).mp (root.tree.valid_sample
      (Resolved.statementContext clock counters parameters database subqueries initial)
      database initial none)
    obtain ⟨other, hr, _, inputs⟩ := root.readiness_run _ _ _ ready (by decide) _ valid
    rw [ran] at hr
    cases hr
    refine ⟨_, ⟨root, ?_, root.sound _ _ _ _ _ ran valid (inputs rfl)⟩, rfl⟩
    unfold Resolved.Query.link? at linkedRoot
    split at linkedRoot <;> try contradiction
    split at linkedRoot <;> cases linkedRoot
    rfl

/-- For each query statement whose query is listable ({name}`Resolved.Query.listable`) in the
context of the statement: {name}`Resolved.Query.permittedOn` gives
{lean}`(none : Option (Ranked (List Value)))`. Assume block dispatch. -/
theorem Resolved.Query.permittedOn_of_listable {query : Resolved.Query} {clock : Int}
    {counters : Counters} {parameters : List Value} {database : Database}
    {subqueries : List Resolved.Query} {initial : Option Database}
    (listable : query.listable
      (Resolved.statementContext clock counters parameters database subqueries initial)
      database initial = true)
    (branch : query.nestedAnswer subqueries
      (Resolved.statementContext clock counters parameters database subqueries initial)
      database initial (query.runOn clock counters parameters database subqueries initial) = none :=
        by rfl) :
    query.permittedOn clock counters parameters database subqueries initial = none := by
  simp [Resolved.Query.permittedOn, branch, listable]

/-- For each query statement that the meaning does not cover ({name}`Resolved.Query.coveredWith` is
false), for example a compound query: {name}`Resolved.Query.permittedOn` gives
{lean}`(none : Option (Ranked (List Value)))`. Assume block dispatch. -/
theorem Resolved.Query.permittedOn_of_not_covered {query : Resolved.Query} {clock : Int}
    {counters : Counters} {parameters : List Value} {database : Database}
    {subqueries : List Resolved.Query} {initial : Option Database}
    (uncovered : query.coveredWith subqueries = false)
    (branch : query.nestedAnswer subqueries
      (Resolved.statementContext clock counters parameters database subqueries initial)
      database initial (query.runOn clock counters parameters database subqueries initial) = none :=
        by rfl) :
    query.permittedOn clock counters parameters database subqueries initial = none := by
  simp [Resolved.Query.permittedOn, branch, uncovered]

/-- For each context and query that is not an aggregate query ({name}`Resolved.Query.aggregate`
is false), the records on every list of kept rows are certain. Proof sketch: the evaluator maps
each row to one record without consulting a group certificate. -/
theorem Resolved.recordsCertain_of_not_aggregate {context : Resolved.EvalContext}
    {query : Resolved.Query} (aggregate : query.aggregate = false) (rows : List (List Value)) :
    Resolved.recordsCertain context query rows = true := by
  unfold Resolved.recordsCertain
  rw [aggregate]
  rfl

/-- For each context, query that is not an aggregate query and has no {lit}`DISTINCT`, and each
list of source rows: the query is listable on the rows ({name}`Resolved.Query.listableOn`).
Proof sketch: the records step and the {lit}`DISTINCT` step of such a query do not choose. -/
theorem Resolved.Query.listableOn_of_plain {context : Resolved.EvalContext} {query : Resolved.Query}
    (aggregate : query.aggregate = false) (distinct : query.distinct = none)
    (rows : List (List Value)) : query.listableOn context rows = true := by
  have records : Resolved.recordsCertain context query (Resolved.filtered context query rows) =
      true := Resolved.recordsCertain_of_not_aggregate aggregate _
  unfold Resolved.Query.listableOn Resolved.Query.headCertain Resolved.Query.distinctRecordsCertain
  rw [records, distinct]
  exact Bool.or_true _

/-- For each query statement whose query is not an aggregate query and has no {lit}`DISTINCT`:
{name}`Resolved.Query.permittedOn` gives {lean}`(none : Option (Ranked (List Value)))`.
Assume block dispatch. Proof sketch: with source rows the query is listable
({name}`Resolved.Query.listableOn_of_plain`); without source rows the readiness check refuses. -/
theorem Resolved.Query.permittedOn_of_plain {query : Resolved.Query} {clock : Int}
    {counters : Counters} {parameters : List Value} {database : Database}
    {subqueries : List Resolved.Query} {initial : Option Database}
    (aggregate : query.aggregate = false) (distinct : query.distinct = none)
    (branch : query.nestedAnswer subqueries
      (Resolved.statementContext clock counters parameters database subqueries initial)
      database initial (query.runOn clock counters parameters database subqueries initial) = none :=
        by rfl) :
    query.permittedOn clock counters parameters database subqueries initial = none := by
  unfold Resolved.Query.permittedOn Resolved.Query.readiness Resolved.Query.listable
  simp only [branch]
  cases found : query.source
      (Resolved.statementContext clock counters parameters database subqueries initial) database
        initial with
  | none => simp
  | some source => simp [Resolved.Query.listableOn_of_plain aggregate distinct]

/-- For each query statement on which the readiness check ({name}`Resolved.Query.readiness`) in
the context of the statement does not give {name}`Resolved.Readiness.noneFails`:
{name}`Resolved.Query.permittedOn` gives {lean}`(none : Option (Ranked (List Value)))`.
Assume block dispatch. -/
theorem Resolved.Query.permittedOn_of_not_noneFails {query : Resolved.Query} {clock : Int}
    {counters : Counters} {parameters : List Value} {database : Database}
    {subqueries : List Resolved.Query} {initial : Option Database}
    (failing : query.readiness
      (Resolved.statementContext clock counters parameters database subqueries initial)
      database initial ≠ .noneFails)
    (branch : query.nestedAnswer subqueries
      (Resolved.statementContext clock counters parameters database subqueries initial)
      database initial (query.runOn clock counters parameters database subqueries initial) = none :=
        by rfl) :
    query.permittedOn clock counters parameters database subqueries initial = none := by
  simp [Resolved.Query.permittedOn, branch, failing]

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
  simp only [Resolved.statementContext_agrees clock counters parameters first second subqueries
    before after nested, query.runOn_agrees clock counters parameters first second subqueries
      before after own nested, query.nestedAnswer_agrees subqueries _ own nested,
    Resolved.Query.source_agrees _ first second before after query own]
end Belay.Sqlite.Model
