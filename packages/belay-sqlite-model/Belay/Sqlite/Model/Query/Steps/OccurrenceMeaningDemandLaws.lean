module

import all Belay.Sqlite.Model.Query.Eval.BlockCertificate
import all Belay.Sqlite.Model.Query.Eval.CompoundChoices
import all Belay.Sqlite.Model.Query.Eval.NestedCompound
import all Belay.Sqlite.Model.Query.Eval.NestedQuery
import all Belay.Sqlite.Model.Query.Eval.NestedRun
import all Belay.Sqlite.Model.Query.Eval.QueryResults
import all Belay.Sqlite.Model.Query.Eval.QueryWindow
import all Belay.Sqlite.Model.Query.Steps.BlockMeaningDemandLaws
import all Belay.Sqlite.Model.Query.Steps.BlockMeaningLaws
import all Belay.Sqlite.Model.Query.Steps.BlockRelationLaws
import all Belay.Sqlite.Model.Query.Steps.CompoundFoldLaws
import all Belay.Sqlite.Model.Query.Steps.DerivedSourceLaws
import all Belay.Sqlite.Model.Query.Steps.ExpressionGroupAgreementLaws
import all Belay.Sqlite.Model.Query.Steps.FiniteDemandLaws
import all Belay.Sqlite.Model.Query.Steps.NestedInputsLaws
import all Belay.Sqlite.Model.Query.Steps.NestedMeaningLaws
import all Belay.Sqlite.Model.Query.Steps.NestedRankLaws
import all Belay.Sqlite.Model.Query.Steps.SourceBagsLaws
import all Belay.Sqlite.Model.Query.Steps.SourceKind
import all Belay.Sqlite.Model.Query.Steps.SourceMeaningDemandLaws
public import Belay.Sqlite.Model.Query.Eval.BlockCertificate
public import Belay.Sqlite.Model.Query.Eval.CompoundChoices
public import Belay.Sqlite.Model.Query.Eval.NestedCompound
public import Belay.Sqlite.Model.Query.Eval.NestedQuery
public import Belay.Sqlite.Model.Query.Eval.QueryResults
public import Belay.Sqlite.Model.Query.Steps.BlockRelationLaws
public import Belay.Sqlite.Model.Query.Steps.ExpressionGroupAgreementLaws
public import Belay.Sqlite.Model.Query.Steps.FiniteDemandLaws
public import Belay.Sqlite.Model.Query.Steps.NestedMeaningLaws
public import Belay.Sqlite.Model.Query.Steps.SourceBagsLaws
public import Belay.Sqlite.Model.Query.Steps.SourceKind

public section

set_option doc.verso true

/-! A selected forest derivation uses finitely many expression reads. -/

namespace Belay.Sqlite.Model.Resolved
open Bags

variable {ι κ : Type} {R : κ → ι → Prop} {a : EvalContext} {other : ι → EvalContext}
variable (keep : ∀ row, FiniteDemand R fun i => a.AgreesAt (other i) row)

include keep in
/-- If agreement on each row has finite demand, a result permitted by the first
source fold stays permitted under agreement on finitely many reads. Preserve the state
at one join before keeping the reads of the following joins. Each derived source
uses the bag of the chosen child ranking. -/
theorem demand_joinMeanings (db : Database) (initial : Option Database)
    (js : List QuerySource) (rs : List (Ranked (List Value))) (s out : SourceBag)
    (sel : joinMeanings a db initial js rs s out) :
    FiniteDemand R fun i => joinMeanings (other i) db initial js rs s out := by
  induction js generalizing rs s with
  | nil => cases rs <;> exact FiniteDemand.always fun _ => sel
  | cons j js ih =>
    cases h : j.source with
    | subquery idx width =>
      cases rs with
      | nil => simp [joinMeanings, h, Source.isSubquery] at sel
      | cons r rs =>
        simp only [joinMeanings, h, Source.isSubquery, ↓reduceIte, ND.bind_apply,
          QuerySource.sourceMeaning_derived_iff _ _ _ _ _ h, ND.pure_apply, exists_eq_left]
          at sel ⊢
        apply ((s.demand_joinCandidates keep j width r.toBag).both (ih _ _ sel)).imp
        exact fun _ hh => hh.1 ▸ hh.2
    | table _ | initialTable _ | each _ _ | pragma _ =>
      have plain : j.source.isSubquery = false := by simp [h, Source.isSubquery]
      simp only [joinMeanings, plain, Bool.false_eq_true, ↓reduceIte, ND.bind_apply] at sel ⊢
      obtain ⟨next, joined, rest⟩ := sel
      apply ((j.demand_joinBag keep db initial s).both (ih _ _ rest)).imp
      intro i hh
      refine ⟨next, (QuerySource.sourceMeaning_plain_iff _ _ _ _ _ plain _ _).mpr ?_, hh.2⟩
      exact hh.1.symm.trans ((QuerySource.sourceMeaning_plain_iff _ _ _ _ _ plain _ _).mp joined)

include keep in
/-- A permitted block result uses finite reads if each selected child ranking does.
Keep the window parameters, then the selected child inputs, source join and clause
derivation. A skipped source needs only the window parameters. -/
private theorem block (db : Database) (initial : Option Database) (q : Query) (s : SourceBag)
    {ms : List (ND (Ranked (List Value)))} {ns : ι → List (ND (Ranked (List Value)))}
    (children : ∀ rs, (ms.mapM id : ND _) rs →
      FiniteDemand R fun i => ((ns i).mapM id : ND _) rs) {r}
    (ok : q.blockOccurrenceMeaning a db initial s ms r) :
    FiniteDemand R fun i => q.blockOccurrenceMeaning (other i) db initial s (ns i) r := by
  unfold Query.blockOccurrenceMeaning at ok ⊢
  cases hs : q.skipsDerived a with
  | true =>
    apply (keep []).imp
    intro i h
    have skip : q.skipsDerived (other i) = true := by simpa [Query.skipsDerived, ← h.2.1] using hs
    simpa only [skip, hs, ↓reduceIte] using ok
  | false =>
    simp only [hs, Bool.false_eq_true, ↓reduceIte, ND.bind_apply] at ok
    obtain ⟨rs, chosen, src, joined, b, bound, permitted⟩ := ok
    apply ((keep []).both ((children rs chosen).both
      ((demand_joinMeanings keep db initial q.sources rs s src joined).both
        (b.demand_blockMeaning keep src.rows permitted)))).imp
    intro i h
    have skip : q.skipsDerived (other i) = false := by
      simpa [Query.skipsDerived, ← h.1.2.1] using hs
    simp only [skip, Bool.false_eq_true, ↓reduceIte]
    exact ⟨_, h.2.1, _, h.2.2.1, b, h.1.2.1 ▸ bound, h.2.2.2⟩

include keep in
/-- Once operand rankings have been preserved, a compound needs the window parameters
and the sort expressions on its outer row. The compound fold itself reads only the
operand bags. -/
private theorem compound (cmp : Compound) (q : Query) (outer : List Value)
    {ms : List (ND (Ranked (List Value)))} {ns : ι → List (ND (Ranked (List Value)))}
    (children : ∀ rs, (ms.mapM id : ND _) rs →
      FiniteDemand R fun i => ((ns i).mapM id : ND _) rs) {r}
    (ok : cmp.occurrenceMeaning a q outer ms r) :
    FiniteDemand R fun i => cmp.occurrenceMeaning (other i) q outer (ns i) r := by
  obtain ⟨b, hb, rs, selected, len, bag, fold, ranked⟩ := ok
  apply ((keep outer).both (children rs selected)).imp
  intro i h
  refine ⟨b, h.1.2.1 ▸ hb, rs, h.2, len, bag, fold, ?_⟩
  have eq (row) : q.compoundRecord a outer row = q.compoundRecord (other i) outer row := by
    simp only [Query.compoundRecord, fun e => (h.1.eval e).1]
  rwa [← funext eq]

variable {σ : Type}

/-- Each selection from a forest has a finite demand on its indexed contexts. Give
the contexts in either stack by mapping the same list of indices. When each context
can preserve its reads on a given row, all selected rankings persist together.
Induct over occurrences. A child uses the next context, or an empty result at exhausted
depth. At a block or compound, combine the child demands with the local clause demands. -/
theorem Occurrences.demand_meanings (ctx : σ → EvalContext) (next : ι → σ → EvalContext)
    (keep : ∀ s row, FiniteDemand R fun i => (ctx s).AgreesAt (next i s) row)
    (db : Database) (initial : Option Database) (t : Occurrences) (s : σ)
    (outer : Option (List Value)) (below : Option (List σ)) {rs}
    (sel : ((t.meanings (ctx s) db initial outer (below.map (·.map ctx))).mapM id : ND _) rs) :
    FiniteDemand R fun i => ((t.meanings (next i s) db initial outer
      (below.map (·.map (next i)))).mapM id : ND _) rs := by
  induction t generalizing s outer below rs with
  | nil => exact FiniteDemand.always fun _ => sel
  | cons q cs ss ih rest =>
    simp only [meanings] at sel ⊢
    obtain ⟨r, tail, rfl, head, hs⟩ := (select_cons_iff ..).mp sel
    refine (FiniteDemand.both ?_ (rest _ _ _ hs)).imp
      (fun _ h => (select_cons_iff ..).mpr ⟨_, _, rfl, h.1, h.2⟩)
    cases hq : q.compound <;> simp only [hq, id_eq] at head ⊢
    all_goals first
      | apply block (keep s) db initial q _ _ head
      | apply compound (keep s) _ q _ _ head
    all_goals
      intro vals hv
      cases below with
      | none => exact ih s _ none hv
      | some ls =>
        cases ls with
        | nil => exact FiniteDemand.always fun _ => hv
        | cons hd ls => exact ih hd _ (some ls) hv

end Belay.Sqlite.Model.Resolved
