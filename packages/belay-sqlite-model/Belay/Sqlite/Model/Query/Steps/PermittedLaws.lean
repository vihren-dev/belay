module

public import Belay.Sqlite.Model.Query.Calm.QueryReadiness
public import Belay.Sqlite.Model.Query.Eval.ExpressionRuns
public import Belay.Sqlite.Model.Query.Eval.NestedDispatch
public import Belay.Sqlite.Model.Query.Eval.NestedExecution
public import Belay.Sqlite.Model.Query.Eval.NestedQuery
public import Belay.Sqlite.Model.Query.Eval.PossibleSources
public import Belay.Sqlite.Model.Query.Eval.QueryEvaluation
public import Belay.Sqlite.Model.Query.Eval.QueryOperations
public import Belay.Sqlite.Model.Query.Eval.QueryOutputs
public import Belay.Sqlite.Model.Query.Steps.BlockCertainty
public import Belay.Sqlite.Model.Query.Steps.ExpressionLaws
public import Belay.Sqlite.Model.Query.Steps.NestedCertificate
public import Belay.Sqlite.Model.Query.Steps.NestedCheck
public import Belay.Sqlite.Model.Query.Steps.NestedLaws
public import Belay.Sqlite.Model.Query.Steps.PermittedRun
public import Belay.Sqlite.Model.Query.Steps.SourceOccurrenceAgreementLaws
import Belay.Sqlite.Model.Query.Steps.ExpressionTableDepthLaws
import all Belay.Sqlite.Model.Query.Calm.ExpressionAdmission
import all Belay.Sqlite.Model.Query.Calm.NestedReadiness
import all Belay.Sqlite.Model.Query.Calm.OperandReadiness
import all Belay.Sqlite.Model.Query.Calm.QueryReadiness
import all Belay.Sqlite.Model.Query.Calm.ReadinessLaws
import all Belay.Sqlite.Model.Query.Eval.ExpressionRuns
import all Belay.Sqlite.Model.Query.Eval.NestedDispatch
import all Belay.Sqlite.Model.Query.Eval.NestedExecution
import all Belay.Sqlite.Model.Query.Eval.NestedQuery
import all Belay.Sqlite.Model.Query.Eval.PossibleSources
import all Belay.Sqlite.Model.Query.Eval.QueryEvaluation
import all Belay.Sqlite.Model.Query.Eval.QueryOperations
import all Belay.Sqlite.Model.Query.Eval.QueryOutputs
import all Belay.Sqlite.Model.Query.Eval.QueryRulesLaws
import all Belay.Sqlite.Model.Query.Steps.BlockCertainty
import all Belay.Sqlite.Model.Query.Steps.BlockListingLaws
import all Belay.Sqlite.Model.Query.Steps.BlockMeaningLaws
import all Belay.Sqlite.Model.Query.Steps.ExpressionEntryDemandLaws
import all Belay.Sqlite.Model.Query.Steps.ExpressionGuardLaws
import all Belay.Sqlite.Model.Query.Steps.ExpressionLaws
import all Belay.Sqlite.Model.Query.Steps.ExpressionListings
import all Belay.Sqlite.Model.Query.Steps.ExpressionRootReadinessLaws
import all Belay.Sqlite.Model.Query.Steps.ExpressionStructureLaws
import all Belay.Sqlite.Model.Query.Steps.ListingAgreementLaws
import all Belay.Sqlite.Model.Query.Steps.NestedCertificate
import all Belay.Sqlite.Model.Query.Steps.NestedCheck
import all Belay.Sqlite.Model.Query.Steps.NestedCheckLaws
import all Belay.Sqlite.Model.Query.Steps.NestedLaws
import all Belay.Sqlite.Model.Query.Steps.NestedRankLaws
import all Belay.Sqlite.Model.Query.Steps.NestedReadinessLaws
import all Belay.Sqlite.Model.Query.Steps.PermittedRun
import all Belay.Sqlite.Model.Query.Steps.SourceOccurrenceAgreementLaws

public section

set_option doc.verso true

/-! Soundness and absence of permitted samples for SELECT statements. -/
namespace Belay.Sqlite.Model
open Belay.Sqlite.Model.Bags
/-- If the expression dispatcher supplies a sample with any listing tag, the root meaning
permits its ranking. The guards give total reads and a ranked sample run. Apply the root soundness law
to the valid sample. The group rows arrange this ranking in their sample order. -/
theorem Resolved.ExpressionRoot.meaning_of_answer {q : Resolved.Query}
    (p : Resolved.ExpressionRoot q) (ctx : Resolved.EvalContext) (db : Database)
    (initial : Option Database) (present : Option (Resolved.SourceRows × Resolved.QueryRun))
    {r : Resolved.NestedResult} {listed : Option (List (Ranked (List Value)))}
    (answer : p.answer ctx db initial present = some (.rows r listed)) :
    p.meaning ctx db initial r.ranked := by
  unfold Resolved.ExpressionRoot.answer at answer
  dsimp only at answer
  split at answer <;> try contradiction
  split at answer
  · rename_i gates
    obtain ⟨⟨⟨total, _⟩, _⟩, _⟩ := (by simpa only [Bool.and_eq_true] using gates : _ ∧ _)
    split at answer
    · rename_i run ran
      split at answer
      · rename_i ranked
        cases answer
        exact p.sound ctx db initial p.sample (p.valid_sample ..)
          (p.readsSucceed_of_total ctx db initial total [] (Resolved.ExpressionTable.valid_nil ..))
          ran ranked
      · split at answer <;> cases answer
    · split at answer <;> cases answer
  · split at answer <;> cases answer

/-- If a block over base sources has a clean expression list and the readiness check says
all choices succeed, assume also that {name}`Resolved.Query.readerRoot?` selects no root.
Then the source exists and the meaning permits the default ranking.
The readiness law supplies the bound window. Apply block soundness on those source rows. -/
theorem Resolved.Query.meaning_of_noneFails {context : Resolved.EvalContext}
    {query : Resolved.Query} {database : Database} {initial : Option Database}
    {subs : List Resolved.Query} (simple : query.compound = none)
    (base : query.sources.all (!·.source.isSubquery) = true)
    (clean : (query :: subs).all Resolved.Query.withoutExpressionSubqueries = true)
    (ready : query.readiness context database initial = .noneFails)
    (structural : query.readerRoot? subs context = none := by rfl) :
    ∃ src, query.source context database initial = some src ∧
      query.meaning context database initial subs (query.rankedRun context src.rows {}) := by
  obtain ⟨src, found, _, good⟩ := query.sourceRuns_of_noneFails ready
  have v := Resolved.BlockCertificate.valid_default context query src.rows
  exact ⟨src, found, (Resolved.Query.meaning_iff simple base clean found _ structural).mpr
    (Resolved.Query.meaningOn_rankedRun simple
      (Resolved.Query.binds_of_run context _ {} simple (good {} v).2.2) v)⟩

/-- Suppose the root has no expression subquery whenever the subquery list is empty.
For every sample returned by {name}`Resolved.Query.permittedOn`, the query meaning permits
a ranking whose canonical form equals that sample. Without a sample this requires nothing.
For a block, {name}`Resolved.Query.meaning_of_noneFails` gives the default ranking.
For a linked answer, {name}`Resolved.LinkedRoot.readiness_run` gives the successful sample
run and {name}`Resolved.LinkedRoot.sound` puts its ranking in the meaning. For an expression
root, {name}`Resolved.ExpressionRoot.meaning_of_answer` gives the permitted sample ranking. -/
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
        (by simp [-Resolved.statementContext_nil, Resolved.Query.readerRoot?,
          Resolved.statementContext_aggregates, guard])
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
    split at answer
    · rename_i p reader
      rw [Resolved.Query.meaning, reader]
      exact ⟨_, p.meaning_of_answer _ _ _ _ answer, rfl⟩
    · rename_i reader
      unfold Resolved.Query.structuralAnswer at answer
      split at answer
      case h_2 => split at answer <;> cases answer
      rename_i same
      cases answer
      replace answer := same
      unfold Resolved.Query.linkedAnswer at answer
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
      obtain ⟨other, hr, _, inputs⟩ := root.readiness_run _ _ _ ready (by intro eq; cases eq) _ valid
      rw [ran] at hr
      cases hr
      rw [Resolved.Query.meaning, reader]
      refine ⟨_, ⟨root, ?_, root.sound _ _ _ _ _ ran valid (inputs rfl)⟩, rfl⟩
      unfold Resolved.Query.link? at linkedRoot
      split at linkedRoot <;> try contradiction
      split at linkedRoot <;> cases linkedRoot
      rfl

/-! How coverage and readiness constrain the permitted ranking. -/

open Bags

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
/-- Run a query by mapping its evaluator over the selected source.
Proof sketch: unfold the query operation at the supplied inputs. -/
theorem Resolved.Query.runOn_eq (query : Resolved.Query) (clock : Int) (counters : Counters)
    (parameters : List Value) (database : Database) (subqueries : List Resolved.Query)
    (initial : Option Database) :
    query.runOn clock counters parameters database subqueries initial =
  let context := Resolved.statementContext clock counters parameters database subqueries initial
  (query.source context database initial).map fun source => (source, query.run context source.rows) := by rfl

/-- Possible rankings use a nested listing when present and otherwise evaluate the bound query.
Proof sketch: unfold the query operation at the supplied inputs. -/
theorem Resolved.Query.possibleOn_eq (query : Resolved.Query) (clock : Int) (counters : Counters)
    (parameters : List Value) (database : Database) (subqueries : List Resolved.Query)
    (initial : Option Database) :
    query.possibleOn clock counters parameters database subqueries initial =
  let context := Resolved.statementContext clock counters parameters database subqueries initial
  let ran := query.runOn clock counters parameters database subqueries initial
  match query.nestedAnswer subqueries context database initial ran with
  | some (.rows _ (some rankings)) => some rankings
  | some .refused | some .overflow | some .mismatch | some .function
  | some (.rows _ none) => none
  | none => (query.source context database initial).bind fun source =>
      (query.bindWindow parameters).map fun bound => bound.possibleResults context source.rows := by rfl

/-- A permitted sample comes from the nested answer or a covered, safe, unlistable block.
Proof sketch: unfold the query operation at the supplied inputs. -/
theorem Resolved.Query.permittedOn_eq (query : Resolved.Query) (clock : Int) (counters : Counters)
    (parameters : List Value) (database : Database) (subqueries : List Resolved.Query)
    (initial : Option Database) :
    query.permittedOn clock counters parameters database subqueries initial =
  let context := Resolved.statementContext clock counters parameters database subqueries initial
  let ran := query.runOn clock counters parameters database subqueries initial
  match query.nestedAnswer subqueries context database initial ran with
  | some (.rows sample none) => some (Ranked.canon (sample.groups.map Bag.ofList))
  | some .refused | some .overflow | some .mismatch | some .function
  | some (.rows _ (some _)) => none
  | none =>
    if query.coveredWith subqueries && query.readiness context database initial == .noneFails &&
        !query.listable context database initial then
      (query.source context database initial).map fun src =>
        (query.rankedRun context src.rows {}).canon
    else none := by rfl

end Belay.Sqlite.Model
