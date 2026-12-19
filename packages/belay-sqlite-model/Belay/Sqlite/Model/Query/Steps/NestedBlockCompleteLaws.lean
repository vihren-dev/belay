module

import all Belay.Sqlite.Model.Query.Eval.BlockCertificate
import all Belay.Sqlite.Model.Query.Eval.BlockCertificateValidityLaws
import all Belay.Sqlite.Model.Query.Eval.NestedCompound
import all Belay.Sqlite.Model.Query.Eval.NestedRun
import all Belay.Sqlite.Model.Query.Eval.PossibleResults
import all Belay.Sqlite.Model.Query.Eval.QueryEval
import all Belay.Sqlite.Model.Query.Eval.QueryFunctions
import all Belay.Sqlite.Model.Query.Eval.QueryResults
import all Belay.Sqlite.Model.Query.Eval.QueryRun
import all Belay.Sqlite.Model.Query.Eval.QueryWindow
import all Belay.Sqlite.Model.Query.Steps.BlockCertificateValid
import all Belay.Sqlite.Model.Query.Steps.BlockMeaningLaws
import all Belay.Sqlite.Model.Query.Steps.BlockRelationLaws
import all Belay.Sqlite.Model.Query.Steps.NestedBlockSoundLaws
import all Belay.Sqlite.Model.Query.Steps.NestedInputsLaws
import all Belay.Sqlite.Model.Query.Steps.NestedJoinLaws
import all Belay.Sqlite.Model.Query.Steps.NestedMeaningLaws
import all Belay.Sqlite.Model.Query.Steps.NestedValidityLaws
import all Belay.Sqlite.Model.Query.Steps.RankedRun
import all Belay.Sqlite.Model.Query.Steps.SourceBagsLaws
public import Belay.Sqlite.Model.Query.Eval.BlockCertificate
public import Belay.Sqlite.Model.Query.Eval.NestedCompound
public import Belay.Sqlite.Model.Query.Eval.NestedRun
public import Belay.Sqlite.Model.Query.Eval.QueryEval
public import Belay.Sqlite.Model.Query.Eval.QueryFunctions
public import Belay.Sqlite.Model.Query.Eval.QueryRun
public import Belay.Sqlite.Model.Query.Steps.NestedInputsLaws
public import Belay.Sqlite.Model.Query.Steps.NestedJoinLaws
public import Belay.Sqlite.Model.Query.Steps.NestedMeaningLaws
public import Belay.Sqlite.Model.Query.Steps.SourceBagsLaws

public section

set_option doc.verso true

/-! Construct a block witness after selecting the child witnesses. -/

namespace Belay.Sqlite.Model.Resolved
open Bags

/-- For every permitted block result and every way to realize the permitted child rankings,
some choices at the block represent the result. If the run cannot supply a ranking, its
choices still pass. This holds with either setting of the table-read check. Select children
first. A successful join fixes the source list for the parent choices. -/
theorem Query.blockOccurrence_complete (ctx : EvalContext) (db : Database)
    (initial : Option Database) {q : Query} (simple : q.compound = none) (seed : SourceRows)
    (ms : List (ND (Ranked (List Value)))) (r : Ranked (List Value))
    (allowed : q.blockOccurrenceMeaning ctx db initial seed.toBag ms r)
    {α : Type} (uses : α → List (Query × Option NestedResult))
    (sample : α)
    (children : ∀ rs, (ms.mapM id : ND _) rs →
      ∃ a, (((uses a).map Prod.snd).mapM represents : ND _) rs)
    (tableReads : Bool := false) :
    ∃ a c, represents (q.runBlockOccurrences ctx db initial seed c
      (fun _ => uses a) tableReads) r := by
  by_cases skip : q.skipsDerived ctx = true
  · have empty : r = [] := by simpa [blockOccurrenceMeaning, skip] using allowed
    exact ⟨sample, {}, by simp [runBlockOccurrences, skip, represents, NestedResult.ranked, empty]⟩
  · have noSkip := Bool.eq_false_iff.mpr skip
    simp only [blockOccurrenceMeaning, noSkip, Bool.false_eq_true, ↓reduceIte,
      ND.bind_apply] at allowed
    obtain ⟨rs, selected, source, join, meaning⟩ := allowed
    obtain ⟨a, picked⟩ := children rs selected
    have mapped : (((uses a).map Prod.snd).mapM represents : ND _) rs := by
      exact picked
    obtain ⟨_, valid, ranks⟩ := represents_list mapped
    have ok : ((uses a).all fun u => u.2.all (·.valid)) = true := by
      simpa [List.all_map, Function.comp_def] using valid
    refine ⟨a, ?_⟩
    have bound := meaning
    obtain ⟨b, binds, _⟩ := bound
    have noMismatch : ((q.bindWindow ctx.parameters).isNone && q.directProjection) = false := by
      simp [binds]
    simp only [runBlockOccurrences, noSkip, Bool.false_eq_true, ↓reduceIte, noMismatch, bind,
      Option.bind, pure, ok]
    cases joined : q.joinOccurrences ctx db initial q.sources (uses a) seed with
    | none => exact ⟨{}, by simp [represents]⟩
    | some res =>
      cases res with
      | error ending => exact ⟨{}, by simp [represents]⟩
      | ok src =>
        by_cases inputs : ((uses a).all fun u => u.2.any (·.hasRanking)) = true
        · have ranksEq := ranks (by simpa [List.all_map, Function.comp_def] using inputs)
          simp only [List.map_map, Function.comp_def] at ranksEq
          subst rs
          have sameBag := (q.joinMeanings_iff ctx db initial q.sources (uses a) _ seed src
            (mapM_ranked (uses a) inputs) joined source).mp join
          subst source
          obtain ⟨c, localValid, eqRank⟩ := Query.exists_certificate_of_meaningOn
            (rows := src.rows) simple meaning
          refine ⟨c, ?_⟩
          simp only [rankedRun, rankedResults, binds, Option.map_some, Option.getD_some] at eqRank
          cases tableReads <;>
            simp [represents, inputs, NestedResult.ranked, binds, windowGroups,
              Function.comp_def, (BlockCertificate.valid_iff ..).mpr localValid, eqRank]
        · exact ⟨{}, by cases tableReads <;> simp [represents, inputs, BlockCertificate.valid]⟩

end Belay.Sqlite.Model.Resolved
