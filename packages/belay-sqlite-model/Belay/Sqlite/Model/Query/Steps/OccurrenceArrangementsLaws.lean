module

import Belay.Sqlite.Model.Bags.ArrangeLaws
import Belay.Sqlite.Model.Bags.CollectionLaws
import all Belay.Sqlite.Model.Query.Eval.BlockCertificate
import all Belay.Sqlite.Model.Query.Eval.BlockCertificateValidityLaws
import all Belay.Sqlite.Model.Query.Eval.CompoundChoices
import all Belay.Sqlite.Model.Query.Eval.CompoundRows
import all Belay.Sqlite.Model.Query.Eval.CompoundRun
import all Belay.Sqlite.Model.Query.Eval.NestedCompound
import all Belay.Sqlite.Model.Query.Eval.NestedQuery
import all Belay.Sqlite.Model.Query.Eval.NestedRun
import all Belay.Sqlite.Model.Query.Eval.PossibleResults
import all Belay.Sqlite.Model.Query.Eval.PossibleResultsLaws
import all Belay.Sqlite.Model.Query.Eval.QueryEval
import all Belay.Sqlite.Model.Query.Eval.QueryFunctions
import all Belay.Sqlite.Model.Query.Eval.QueryResults
import all Belay.Sqlite.Model.Query.Eval.QueryRun
import all Belay.Sqlite.Model.Query.Eval.QueryWindow
import all Belay.Sqlite.Model.Query.Eval.QueryWindowLaws
import all Belay.Sqlite.Model.Query.Steps.BlockCertificateLaws
import all Belay.Sqlite.Model.Query.Steps.BlockCertificateValid
import all Belay.Sqlite.Model.Query.Steps.ExpressionRootCompleteLaws
import all Belay.Sqlite.Model.Query.Steps.MeaningOrderLaws
import all Belay.Sqlite.Model.Query.Steps.NestedCertificate
import all Belay.Sqlite.Model.Query.Steps.NestedInputsLaws
import all Belay.Sqlite.Model.Query.Steps.NestedJoinLaws
import all Belay.Sqlite.Model.Query.Steps.NestedMeaningLaws
public import Belay.Sqlite.Model.Query.Eval.BlockCertificate
public import Belay.Sqlite.Model.Query.Eval.CompoundChoices
public import Belay.Sqlite.Model.Query.Eval.NestedCompound
public import Belay.Sqlite.Model.Query.Eval.NestedQuery
public import Belay.Sqlite.Model.Query.Eval.NestedRun
public import Belay.Sqlite.Model.Query.Eval.PossibleResults
public import Belay.Sqlite.Model.Query.Eval.QueryEval
public import Belay.Sqlite.Model.Query.Eval.QueryFunctions
public import Belay.Sqlite.Model.Query.Eval.QueryRun
public import Belay.Sqlite.Model.Query.Steps.NestedCertificate
public import Belay.Sqlite.Model.Query.Steps.NestedJoinLaws
public import Belay.Sqlite.Model.Query.Steps.NestedMeaningLaws

public section

set_option doc.verso true

/-! A structural certificate can realize each arrangement of its result. -/

namespace Belay.Sqlite.Model.Bags.Ranked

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

end Belay.Sqlite.Model.Bags.Ranked

namespace Belay.Sqlite.Model.Resolved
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

end Belay.Sqlite.Model.Resolved
