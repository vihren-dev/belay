module

import Belay.Sqlite.Model.Query.Steps.ExpressionTableDepthLaws
import all Belay.Sqlite.Model.Query.Calm.ExpressionAdmission
import all Belay.Sqlite.Model.Query.Calm.ExpressionReadiness
import all Belay.Sqlite.Model.Query.Calm.NestedReadiness
import all Belay.Sqlite.Model.Query.Calm.QueryReadiness
import all Belay.Sqlite.Model.Query.Calm.ReadinessLaws
import all Belay.Sqlite.Model.Query.Calm.SingleRanking
import all Belay.Sqlite.Model.Query.Eval.BlockCertificate
import all Belay.Sqlite.Model.Query.Eval.BlockCertificateValidityLaws
import all Belay.Sqlite.Model.Query.Eval.DatabaseSources
import all Belay.Sqlite.Model.Query.Eval.ExpressionLink
import all Belay.Sqlite.Model.Query.Eval.ExpressionTableRun
import all Belay.Sqlite.Model.Query.Eval.NestedCompound
import all Belay.Sqlite.Model.Query.Eval.NestedDispatch
import all Belay.Sqlite.Model.Query.Eval.NestedQuery
import all Belay.Sqlite.Model.Query.Eval.NestedRun
import all Belay.Sqlite.Model.Query.Eval.QueryFunctions
import all Belay.Sqlite.Model.Query.Eval.QueryRun
import all Belay.Sqlite.Model.Query.Eval.SubqueryContext
import all Belay.Sqlite.Model.Query.Steps.BlockListable
import all Belay.Sqlite.Model.Query.Steps.BlockListingLaws
import all Belay.Sqlite.Model.Query.Steps.BlockMeaningLaws
import all Belay.Sqlite.Model.Query.Steps.ExpressionListings
import all Belay.Sqlite.Model.Query.Steps.ExpressionMeaningLaws
import all Belay.Sqlite.Model.Query.Steps.ExpressionRootReadinessLaws
import all Belay.Sqlite.Model.Query.Steps.ExpressionRootSoundLaws
import all Belay.Sqlite.Model.Query.Steps.ExpressionTableValidityLaws
import all Belay.Sqlite.Model.Query.Steps.ExpressionTotalReadsLaws
import all Belay.Sqlite.Model.Query.Steps.NestedAgreementLaws
import all Belay.Sqlite.Model.Query.Steps.NestedCertificate
import all Belay.Sqlite.Model.Query.Steps.NestedCheck
import all Belay.Sqlite.Model.Query.Steps.NestedJoinLaws
import all Belay.Sqlite.Model.Query.Steps.NestedLeafLaws
import all Belay.Sqlite.Model.Query.Steps.NestedMeaningLaws
import all Belay.Sqlite.Model.Query.Steps.NestedReadinessLaws
import all Belay.Sqlite.Model.Query.Steps.NestedRootLaws
import all Belay.Sqlite.Model.Query.Steps.NestedValidityLaws
import all Belay.Sqlite.Model.Query.Steps.PermittedRun
import all Belay.Sqlite.Model.Query.Steps.RankedRun
import all Belay.Sqlite.Model.Query.Steps.SourceKind
public import Belay.Sqlite.Model.Query.Calm.QueryReadiness
public import Belay.Sqlite.Model.Query.Eval.BlockCertificate
public import Belay.Sqlite.Model.Query.Eval.DatabaseSources
public import Belay.Sqlite.Model.Query.Eval.ExpressionLink
public import Belay.Sqlite.Model.Query.Eval.NestedCompound
public import Belay.Sqlite.Model.Query.Eval.NestedDispatch
public import Belay.Sqlite.Model.Query.Eval.NestedQuery
public import Belay.Sqlite.Model.Query.Eval.NestedRun
public import Belay.Sqlite.Model.Query.Eval.QueryFunctions
public import Belay.Sqlite.Model.Query.Eval.QueryRun
public import Belay.Sqlite.Model.Query.Eval.SubqueryContext
public import Belay.Sqlite.Model.Query.Steps.ExpressionMeaningLaws
public import Belay.Sqlite.Model.Query.Steps.NestedCertificate
public import Belay.Sqlite.Model.Query.Steps.NestedCheck
public import Belay.Sqlite.Model.Query.Steps.NestedJoinLaws
public import Belay.Sqlite.Model.Query.Steps.NestedMeaningLaws
public import Belay.Sqlite.Model.Query.Steps.PermittedRun
public import Belay.Sqlite.Model.Query.Steps.RankedRun
public import Belay.Sqlite.Model.Query.Steps.SourceKind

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
        (by simp [Resolved.Query.readerRoot?, Resolved.statementContext_aggregates, guard])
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

end Belay.Sqlite.Model
