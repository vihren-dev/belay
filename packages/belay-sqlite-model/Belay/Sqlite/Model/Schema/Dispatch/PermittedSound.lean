import Belay.Sqlite.Model.Query.Steps.ExpressionTotalReadsLaws
import Belay.Sqlite.Model.Query.Steps.ExpressionTableValidityLaws
import Belay.Sqlite.Model.Query.Steps.ExpressionMeaningLaws
import Belay.Sqlite.Model.Query.Steps.NestedJoinLaws
import Belay.Sqlite.Model.Query.Steps.NestedRootLaws
import Belay.Sqlite.Model.Query.Steps.NestedValidityLaws
import Belay.Sqlite.Model.Query.Steps.NestedMeaningLaws
import Belay.Sqlite.Model.Query.Steps.BlockMeaningLaws
import Belay.Sqlite.Model.Query.Eval.BlockCertificateValidityLaws
import Belay.Sqlite.Model.Query.Steps.ExpressionRootSoundLaws
import Belay.Sqlite.Model.Query.Steps.ExpressionRootReadinessLaws
import Belay.Sqlite.Model.Query.Steps.NestedLeafLaws
import Belay.Sqlite.Model.Schema.Dispatch.PermittedRun
import Belay.Sqlite.Model.Query.Calm.ReadinessLaws
import Belay.Sqlite.Model.Query.Steps.NestedReadinessLaws
import Belay.Sqlite.Model.Query.Steps.BlockListingLaws
import Belay.Sqlite.Model.Schema.Dispatch.NestedAgreement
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
      obtain ⟨other, hr, _, inputs⟩ := root.readiness_run _ _ _ ready (by decide) _ valid
      rw [ran] at hr
      cases hr
      rw [Resolved.Query.meaning, reader]
      refine ⟨_, ⟨root, ?_, root.sound _ _ _ _ _ ran valid (inputs rfl)⟩, rfl⟩
      unfold Resolved.Query.link? at linkedRoot
      split at linkedRoot <;> try contradiction
      split at linkedRoot <;> cases linkedRoot
      rfl

end Belay.Sqlite.Model
