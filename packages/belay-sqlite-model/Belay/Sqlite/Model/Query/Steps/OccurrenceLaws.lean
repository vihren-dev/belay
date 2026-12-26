module

public import Belay.Sqlite.Model.Query.Eval.CompoundExecution
public import Belay.Sqlite.Model.Query.Eval.NestedExecution
public import Belay.Sqlite.Model.Query.Eval.NestedQuery
public import Belay.Sqlite.Model.Query.Eval.PossibleSources
public import Belay.Sqlite.Model.Query.Eval.QueryEvaluation
public import Belay.Sqlite.Model.Query.Eval.QueryOperations
public import Belay.Sqlite.Model.Query.Eval.QueryOutputs
public import Belay.Sqlite.Model.Query.Steps.BlockDemandLaws
public import Belay.Sqlite.Model.Query.Steps.BlockRelationLaws
public import Belay.Sqlite.Model.Query.Steps.ExpressionLaws
public import Belay.Sqlite.Model.Query.Steps.NestedCertificate
public import Belay.Sqlite.Model.Query.Steps.NestedLaws
public import Belay.Sqlite.Model.Query.Steps.SourceBagsLaws
import Belay.Sqlite.Model.Bags.ArrangeLaws
import Belay.Sqlite.Model.Bags.CollectionLaws
import all Belay.Sqlite.Model.Query.Eval.CompoundExecution
import all Belay.Sqlite.Model.Query.Eval.NestedExecution
import all Belay.Sqlite.Model.Query.Eval.NestedQuery
import all Belay.Sqlite.Model.Query.Eval.PossibleResultsLaws
import all Belay.Sqlite.Model.Query.Eval.PossibleSources
import all Belay.Sqlite.Model.Query.Eval.QueryEvaluation
import all Belay.Sqlite.Model.Query.Eval.QueryOperations
import all Belay.Sqlite.Model.Query.Eval.QueryOutputs
import all Belay.Sqlite.Model.Query.Eval.QueryRulesLaws
import all Belay.Sqlite.Model.Query.Steps.BlockCertainty
import all Belay.Sqlite.Model.Query.Steps.BlockCertificateLaws
import all Belay.Sqlite.Model.Query.Steps.BlockDemandLaws
import all Belay.Sqlite.Model.Query.Steps.BlockMeaningLaws
import all Belay.Sqlite.Model.Query.Steps.BlockRelationLaws
import all Belay.Sqlite.Model.Query.Steps.CompoundRelationLaws
import all Belay.Sqlite.Model.Query.Steps.ExpressionLaws
import all Belay.Sqlite.Model.Query.Steps.ExpressionRootReadinessLaws
import all Belay.Sqlite.Model.Query.Steps.MeaningLaws
import all Belay.Sqlite.Model.Query.Steps.NestedCertificate
import all Belay.Sqlite.Model.Query.Steps.NestedLaws
import all Belay.Sqlite.Model.Query.Steps.NestedRankLaws
import all Belay.Sqlite.Model.Query.Steps.SourceBagsLaws

public section

set_option doc.verso true

/-! A selected forest derivation uses finitely many expression reads. -/

namespace Belay.Sqlite.Model

namespace Resolved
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
    | table _ | rowidTable _ | initialTable _ | each _ _ | pragma _ =>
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

end Resolved

/-! A structural certificate can realize each arrangement of its result. -/

namespace Bags.Ranked

/-- Each list that arranges a ranking splits into one list per group. These lists
have the given group bags and concatenate to the arranged list. Split each head
arrangement at its group boundary. -/
theorem exists_lists_of_arrange {α} {r : Ranked α} {l : List α} (h : r.arrange l) :
    ∃ cs : List (List α), cs.map Bag.ofList = r ∧ cs.flatten = l := by
  induction r generalizing l with
  | nil => exact ⟨[], rfl, ((arrange_nil_apply _).mp h).symm⟩
  | cons g gs ih =>
    obtain ⟨a, ha, b, hb, rfl⟩ := (arrange_cons_apply ..).mp h
    obtain ⟨cs, rfl, rfl⟩ := ih hb
    exact ⟨a :: cs, congrArg (· :: cs.map Bag.ofList) ((Bag.arrange_iff ..).mp ha), rfl⟩

end Bags.Ranked

namespace Resolved
open Bags

/-- For every list that arranges the projected window groups, some list of valid tie
choices gives that exact row order. The other certificate fields stay fixed.
Lift the arrangement through the projection and window to a sorted permutation.
Split that permutation into lists and use those lists as the tie choices. -/
theorem Query.exists_ties_of_arrange (q : Query) (rs : List Record) (c : BlockCertificate)
    {rows : List (List Value)}
    (arranged : Ranked.arrange ((q.windowGroups rs c).map Bag.ofList) rows) :
    ∃ ties : List (List Record),
      (∀ xs ∈ ties, ∃ g ∈ Ranked.rankLists q.recordOrder rs, xs.Perm g) ∧
      (q.windowGroups rs { c with ties }).flatten = rows := by
  have h := Ranked.exists_sorted_of_arrange_windowLists q.recordOrder_total q.recordOrder_trans
    q.offset q.limit Prod.fst c.ties rs (by simpa [windowGroups, List.map_map,
      Function.comp_def] using arranged)
  obtain ⟨sorted, perm, ordered, rfl⟩ := h
  obtain ⟨cs, same, flat⟩ := Ranked.exists_lists_of_arrange
    ((Ranked.arrange_rankLists _ q.recordOrder_total q.recordOrder_trans rs sorted).mpr
      ⟨perm, ordered⟩)
  have lookup := Ranked.arrangeGroups_self (Ranked.rankLists q.recordOrder rs) cs
    (by rw [Ranked.rankLists_eq]; exact Ranked.tieGroups_ne_nil _ _)
    (Ranked.rankLists_apart _ q.recordOrder_total q.recordOrder_trans rs) same
  change Ranked.arrangeGroups cs (Ranked.rankLists q.recordOrder rs) = cs at lookup
  refine ⟨cs, ?_, ?_⟩
  · intro xs hx
    have mem := List.mem_map_of_mem (f := Bag.ofList) hx
    rw [same] at mem
    obtain ⟨g, hg, eq⟩ := List.mem_map.mp mem
    exact ⟨g, hg, Bag.ofList_eq_iff.mp eq.symm⟩
  · simp only [windowGroups, lookup, ← List.map_flatten, Ranked.flatten_windowLists, flat]

/-- If a block run is valid and supplies a ranking, every list that arranges this
ranking can be read in exactly that order. Change only the tie choices of the block.
The source and the group choices fix the records. A skipped source gives the empty list. -/
theorem Query.reorder_block (q : Query) (ctx : EvalContext) (db : Database)
    (initial : Option Database) (seed : SourceRows) (c : BlockCertificate)
    (children : Unit → List (Query × Option NestedResult)) (tableReads : Bool)
    {r : NestedResult} {rows : List (List Value)}
    (ran : q.runBlockOccurrences ctx db initial seed c children tableReads = some r)
    (valid : r.valid = true) (ranked : r.hasRanking = true) (arranged : r.ranked.arrange rows) :
    ∃ d r', q.runBlockOccurrences ctx db initial seed d children tableReads = some r' ∧
      r'.valid = true ∧ r'.groups.flatten = rows := by
  unfold runBlockOccurrences at ran ⊢
  split at ran
  · rename_i h
    simp only [h, ↓reduceIte] at ran ⊢
    cases ran
    exact ⟨c, _, rfl, valid, ((Ranked.arrange_nil_apply _).mp arranged).symm⟩
  · rename_i h
    simp only [h] at ran ⊢
    split at ran
    · cases ran; contradiction
    · rename_i hm
      simp only [hm, bind, Option.bind, pure, Pure.pure] at ran ⊢
      cases hj : q.joinOccurrences ctx db initial q.sources (children ()) seed with
      | none => simp [hj] at ran
      | some found =>
        rw [hj] at ran
        cases found with
        | error ending => cases ran; contradiction
        | ok src =>
          simp only [Option.some.injEq] at ran
          subst r
          cases hb : q.bindWindow ctx.parameters with
          | none =>
            cases tableReads <;> simp [hb] at ranked
          | some b =>
            simp only [Bool.and_eq_true] at valid
            simp only [NestedResult.ranked, hb, Option.map_some, Option.getD_some] at arranged
            obtain ⟨ties, legal, ordered⟩ := b.exists_ties_of_arrange _ c arranged
            let d := {c with ties}
            have same (a : Query) : a.uniqueRecords ctx src.rows d =
                a.uniqueRecords ctx src.rows c :=
              a.uniqueRecords_congr ctx src.rows rfl rfl
            have shape := (BlockCertificate.valid_iff ..).mp valid.2
            have good : d.Valid ctx q src.rows := by
              refine ⟨shape.1, ?_, ?_⟩
              · intro xs hx
                exact shape.2.1 xs hx
              · intro xs hx
                obtain ⟨g, hg, hp⟩ := legal xs hx
                obtain ⟨l, o, h⟩ := Query.bindWindow_some _ q b hb
                subst b
                rw [same]
                rw [Ranked.rankLists_eq] at hg
                exact ⟨g, hg, hp⟩
            refine ⟨d, _, rfl, ?_, ?_⟩
            · exact Bool.and_eq_true_iff.mpr ⟨valid.1, (BlockCertificate.valid_iff ..).mpr good⟩
            · simpa only [hb, Option.map_some, Option.getD_some, same] using ordered

/-- Every arrangement of a valid ranked compound run is the row list of another valid
run on the same operand results and operator choices. Only the tie entries change.
Apply the window arrangement law to the combined records after the window binds. -/
theorem Compound.reorder_run (ctx : EvalContext) (q : Query) (cmp : Compound)
    (outer : List Value) (children : List (Option NestedResult)) (c : BlockCertificate)
    (ops : CompoundChoices (compoundOperators cmp.rest)) (tableReads : Bool)
    {r : NestedResult} {rows : List (List Value)}
    (ran : cmp.runOccurrences ctx q outer children c ops tableReads = some r)
    (valid : r.valid = true) (ranked : r.hasRanking = true) (arranged : r.ranked.arrange rows) :
    ∃ d r', cmp.runOccurrences ctx q outer children d ops tableReads = some r' ∧
      r'.valid = true ∧ r'.groups.flatten = rows := by
  unfold runOccurrences at ran ⊢
  split at ran
  · contradiction
  · rename_i h
    simp only [h, pure, Pure.pure, Option.some.injEq] at ran ⊢
    subst r
    cases hb : q.bindWindow ctx.parameters with
    | none => cases tableReads <;> simp [hb] at ranked
    | some b =>
      simp only [NestedResult.ranked, hb, Option.map_some, Option.getD_some] at arranged
      obtain ⟨ties, legal, ordered⟩ := b.exists_ties_of_arrange _ c arranged
      refine ⟨{c with ties}, _, rfl, ?_, ?_⟩
      · simp only [Bool.and_eq_true] at valid ⊢
        refine ⟨valid.1, ⟨valid.2.1, List.all_eq_true.mpr fun xs hx => ?_⟩⟩
        obtain ⟨g, hg, hp⟩ := legal xs hx
        obtain ⟨l, o, h⟩ := Query.bindWindow_some _ q b hb
        subst b
        exact List.any_eq_true.mpr ⟨g, hg, List.isPerm_iff.mpr hp⟩
      · simpa only [hb, Option.map_some, Option.getD_some] using ordered

/-- On any stack, each arrangement of a permitted ranking of a single occurrence has
a certificate whose available run is valid. If that run also has a ranking, its row
list equals the arrangement. A missing run imposes no condition.
Choose a structural certificate for the ranking, then set the tie choices at its root. -/
theorem Occurrences.complete_arrangement {q cs} (ctx : EvalContext) (db : Database)
    (initial : Option Database) (outer : Option (List Value)) (below : Option (List EvalContext))
    {rank : Ranked (List Value)} {rows : List (List Value)}
    (allowed : ∃ m ∈ (Occurrences.cons q cs .nil).meanings ctx db initial outer below, m rank)
    (arranged : rank.arrange rows) :
    ∃ c, ∀ r ∈ ((Occurrences.cons q cs .nil).run ctx db initial c outer below).head?.join,
      r.valid = true ∧ (r.hasRanking = true → r.groups.flatten = rows) := by
  obtain ⟨c, rep⟩ := Occurrences.complete_head ctx db initial outer below allowed
  cases h : ((Occurrences.cons q cs .nil).run ctx db initial c outer below).head?.join with
  | none => exact ⟨c, by simp [h]⟩
  | some r =>
    obtain ⟨v, eq⟩ := rep r h
    by_cases rank : r.hasRanking = true
    · have a := eq rank ▸ arranged
      simp only [run, List.head?_cons, Option.join_some] at h
      cases kind : q.compound <;> cases q <;> cases kind <;> dsimp only at h
      · obtain ⟨d, r', hr, vr, read⟩ := Query.reorder_block _ ctx db initial _ _ _ _ h v rank a
        refine ⟨((d, c.1.2), c.2), ?_⟩
        simp only [run, List.head?_cons, Option.join_some, hr, Option.mem_some_iff]
        rintro _ rfl
        exact ⟨vr, fun _ => read⟩
      · obtain ⟨d, r', hr, vr, read⟩ := Compound.reorder_run ctx _ _ _ _ _ _ _ h v rank a
        refine ⟨((d, c.1.2), c.2), ?_⟩
        simp only [run, List.head?_cons, Option.join_some, hr, Option.mem_some_iff]
        rintro _ rfl
        exact ⟨vr, fun _ => read⟩
    · exact ⟨c, by simp [h, v, rank]⟩

end Resolved

end Belay.Sqlite.Model
