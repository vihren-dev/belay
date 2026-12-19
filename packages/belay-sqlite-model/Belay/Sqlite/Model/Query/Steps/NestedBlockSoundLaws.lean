module

import all Belay.Sqlite.Model.Query.Eval.BlockCertificate
import all Belay.Sqlite.Model.Query.Eval.BlockCertificateValidityLaws
import all Belay.Sqlite.Model.Query.Eval.NestedCompound
import all Belay.Sqlite.Model.Query.Eval.NestedRun
import all Belay.Sqlite.Model.Query.Eval.PossibleResults
import all Belay.Sqlite.Model.Query.Eval.QueryFunctions
import all Belay.Sqlite.Model.Query.Eval.QueryResults
import all Belay.Sqlite.Model.Query.Eval.QueryRun
import all Belay.Sqlite.Model.Query.Eval.QueryWindow
import all Belay.Sqlite.Model.Query.Steps.BlockCertificateValid
import all Belay.Sqlite.Model.Query.Steps.BlockMeaningLaws
import all Belay.Sqlite.Model.Query.Steps.NestedInputsLaws
import all Belay.Sqlite.Model.Query.Steps.NestedJoinLaws
import all Belay.Sqlite.Model.Query.Steps.NestedMeaningLaws
import all Belay.Sqlite.Model.Query.Steps.RankedRun
import all Belay.Sqlite.Model.Query.Steps.SourceBagsLaws
public import Belay.Sqlite.Model.Query.Eval.BlockCertificate
public import Belay.Sqlite.Model.Query.Eval.NestedCompound
public import Belay.Sqlite.Model.Query.Eval.NestedRun
public import Belay.Sqlite.Model.Query.Eval.QueryFunctions
public import Belay.Sqlite.Model.Query.Eval.QueryRun
public import Belay.Sqlite.Model.Query.Steps.NestedInputsLaws
public import Belay.Sqlite.Model.Query.Steps.NestedJoinLaws
public import Belay.Sqlite.Model.Query.Steps.NestedMeaningLaws
public import Belay.Sqlite.Model.Query.Steps.SourceBagsLaws

public section

set_option doc.verso true

/-! A block with a ranking witness reads the selected ranking of each child it binds. -/

namespace Belay.Sqlite.Model.Resolved
open Bags

/-- A ready block permits its ranking if its ready child list permits the selected child
rankings. A skipped source needs no witness. Otherwise join the selected bags and apply
the block law to the actual lists of the source fold. -/
theorem Query.blockOccurrence_sound (ctx : EvalContext) (db : Database)
    (initial : Option Database) {q : Query} (simple : q.compound = none) (seed : SourceRows)
    (c : BlockCertificate) (uses : List (Query × Option NestedResult))
    (ms : List (ND (Ranked (List Value))))
    (children : (uses.map Prod.snd).all resultReady = true →
      (ms.mapM id : ND _) (uses.map (fun u => resultRank u.2)))
    (r : NestedResult) (run : q.runBlockOccurrences ctx db initial seed c (fun _ => uses) = some r)
    (valid : r.valid = true) (ranking : r.hasRanking = true) :
    q.blockOccurrenceMeaning ctx db initial seed.toBag ms r.ranked := by
  unfold runBlockOccurrences at run
  unfold blockOccurrenceMeaning
  by_cases skip : q.skipsDerived ctx = true
  · simp [skip] at run ⊢
    subst r
    rfl
  · have skipped := Bool.eq_false_iff.mpr skip
    simp only [skipped, Bool.false_eq_true, ↓reduceIte] at run ⊢
    split at run
    · cases run
      contradiction
    simp only [bind, Option.bind, pure] at run
    cases joined : q.joinOccurrences ctx db initial q.sources uses seed with
    | none => simp [joined] at run
    | some result =>
      cases result with
      | error ending => simp [joined] at run; subst r; contradiction
      | ok src =>
        simp only [joined, Option.some.injEq] at run
        subst r
        simp only [Bool.and_eq_true] at valid ranking
        obtain ⟨bound, binds⟩ := Option.isSome_iff_exists.mp ranking.1
        have ready : (uses.map Prod.snd).all resultReady = true := by
          apply List.all_eq_true.mpr
          intro o mem
          obtain ⟨u, hu, rfl⟩ := List.mem_map.mp mem
          have v := List.all_eq_true.mp valid.1 u hu
          have h := List.all_eq_true.mp ranking.2 u hu
          obtain ⟨q', o⟩ := u
          cases o <;> simp_all [resultReady]
        refine ⟨_, children ready, src.toBag, ?_, ?_⟩
        · exact (q.joinMeanings_iff ctx db initial q.sources uses _ seed src
            (mapM_ranked uses ranking.2) joined _).mpr rfl
        · have localValid := (BlockCertificate.valid_iff ..).mp valid.2
          have permitted := Query.meaningOn_rankedRun simple
            (Option.isSome_iff_exists.mpr ⟨bound, binds⟩) localValid
          simpa [rankedRun, rankedResults, NestedResult.ranked, windowGroups, binds,
            SourceRows.toBag, Function.comp_def] using permitted

end Belay.Sqlite.Model.Resolved
