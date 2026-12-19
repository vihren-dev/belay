module

import all Belay.Sqlite.Model.Query.Calm.ExpressionReadiness
import all Belay.Sqlite.Model.Query.Calm.SingleRanking
import all Belay.Sqlite.Model.Query.Eval.ExpressionLink
import all Belay.Sqlite.Model.Query.Eval.ExpressionTableRun
import all Belay.Sqlite.Model.Query.Eval.NestedQuery
import all Belay.Sqlite.Model.Query.Steps.ExpressionBodyListings
import all Belay.Sqlite.Model.Query.Steps.ExpressionMeaningLaws
import all Belay.Sqlite.Model.Query.Steps.ExpressionRootSoundLaws
import all Belay.Sqlite.Model.Query.Steps.ExpressionSeedMeaningLaws
import all Belay.Sqlite.Model.Query.Steps.ExpressionSingleLevelLaws
import all Belay.Sqlite.Model.Query.Steps.ExpressionTableValidityLaws
import all Belay.Sqlite.Model.Query.Steps.ExpressionTotalReadsLaws
import all Belay.Sqlite.Model.Query.Steps.NestedInputsLaws
import all Belay.Sqlite.Model.Query.Steps.NestedListingLaws
import all Belay.Sqlite.Model.Query.Steps.NestedMeaningLaws
import all Belay.Sqlite.Model.Query.Steps.SourceBagsLaws
public import Belay.Sqlite.Model.Query.Calm.ExpressionReadiness
public import Belay.Sqlite.Model.Query.Eval.ExpressionLink
public import Belay.Sqlite.Model.Query.Eval.ExpressionTableRun
public import Belay.Sqlite.Model.Query.Eval.NestedQuery
public import Belay.Sqlite.Model.Query.Steps.ExpressionBodyListings
public import Belay.Sqlite.Model.Query.Steps.ExpressionMeaningLaws
public import Belay.Sqlite.Model.Query.Steps.NestedMeaningLaws
public import Belay.Sqlite.Model.Query.Steps.SourceBagsLaws

public section

set_option doc.verso true

/-! Possible first rows and rankings for scalar reads. -/

namespace Belay.Sqlite.Model.Resolved
open Bags

/-- Each listed order permutes each tie group separately and keeps the group order.
Conversely all such arrangements occur. Induct on the groups. -/
theorem mem_groupOrders {α : Type} (gs : List (List α)) (rows : List α) :
    rows ∈ groupOrders gs ↔ Ranked.arrange (gs.map Bag.ofList) rows := by
  induction gs generalizing rows with
  | nil => simp [groupOrders]
  | cons g gs ih =>
    simp only [groupOrders, List.map_cons, List.mem_flatMap, List.mem_map, ih,
      mem_permutationsOf, Ranked.arrange_cons_apply, Bag.arrange_ofList_iff]
    constructor <;> rintro ⟨x, hx, xs, hs, eq⟩ <;> exact ⟨x, hx, xs, hs, eq.symm⟩

/-- When the stack length is the body height plus one, a successful fixed-ranking test
lists precisely the arrangements of the body meaning on its enclosing key. Select the
singleton forest at the supplied depth, then enumerate the permutations of each group. -/
theorem ExpressionBody.fixedInputs_iff (b : ExpressionBody) (lower : List EvalContext)
    (db : Database) (initial : Option Database) (key : Option (List Value)) (fuel : Nat)
    (depth : lower.length = b.height + 1) {inputs : List (List (List Value))}
    (listed : b.fixedInputs lower db initial key fuel = some inputs) (rows : List (List Value)) :
    rows ∈ inputs ↔ ∃ rank, b.meaning lower db initial key rank ∧ rank.arrange rows := by
  cases lower with
  | nil => contradiction
  | cons ctx tail =>
    simp only [fixedInputs] at listed
    obtain ⟨rs, fixed, listed⟩ := Option.bind_eq_some_iff.mp listed
    split at listed <;> try contradiction
    rename_i rank
    obtain ⟨_, _, eq⟩ := Option.bind_eq_some_iff.mp listed
    cases eq
    have unique := b.tree.meanings_of_onlyRankings ctx db initial _ fixed
    have body (r) : b.meaning (ctx :: tail) db initial key r ↔ rank = r := by
      have selected := congrFun unique [r]
      have h : b.meaning (ctx :: tail) db initial key r ↔
          ((b.tree.meanings ctx db initial (some (key.getD [])) (some tail)).mapM id : ND _)
            [r] := by
        simp only [ExpressionBody.meaning, depth, Nat.sub_self, List.drop_zero,
          Nat.lt_succ_self, true_and, Occurrences.meanings,
          List.mem_singleton, exists_eq_left, select_cons_iff, List.mapM_nil, ND.pure_apply,
          id_eq, List.cons.injEq]
        simp
        constructor
        · exact fun h => ⟨_, rfl, h⟩
        · rintro ⟨_, rfl, h⟩
          exact h
      rw [selected] at h
      simpa [ND.pure_apply, eq_comm] using h
    simp only [body, exists_eq_left', mem_groupOrders, List.map_map]
    have same : ∀ g : Bag (List Value), (Bag.ofList ∘ Bag.sample rowOrder) g = g :=
      Bag.ofList_sample rowOrder
    simp [List.map_congr_left (fun g _ => same g)]

/-- Suppose the root has one descriptor, its height is below the number of subqueries,
and the total-read check passes. Suppose that on every lower stack and lookup the root
occurrences permit the given ranking exactly when the lookup satisfies the given property.
Then the root permits the ranking exactly when some permitted lookup at the descriptor
height satisfies the property.
Use the sample below the active height, then repeat the chosen context above it. -/
theorem ExpressionRoot.single_leaf_iff {q : Query} (p : ExpressionRoot q) (base : EvalContext)
    (db : Database) (initial : Option Database) {b : ExpressionBody}
    (one : p.expansion.bodies = [b]) (fits : b.height < p.subs.length)
    (total : p.totalReads base db initial = true) (rank : Ranked (List Value))
    (P : (Nat → List Value → SubqueryRun) → Prop)
    (leaf : ∀ f below, (∃ m ∈ p.tree.meanings {base with subqueries := f} db initial none
      (some below), m rank) ↔ P f) :
    p.meaning base db initial rank ↔ ∃ f,
      p.PermittedReads db initial (p.levels base db initial [] b.height) f ∧ P f := by
  let lower := p.levels base db initial [] b.height
  have good := p.permitted_levels base db initial [] b.height (ExpressionTable.valid_nil ..)
    (p.readsSucceed_of_total base db initial total [] (ExpressionTable.valid_nil ..))
  let extra := p.subs.length - (b.height + 1)
  have size : p.subs.length = b.height + 1 + extra := by dsimp [extra]; omega
  have levels := p.single_level_iff base db initial (h := b.height) (lower := lower)
    (by simp [one]) good extra
  simp only [meaning, one, List.isEmpty_cons, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
    size, levels]
  constructor
  · rintro ⟨_, ⟨f, allowed, rfl⟩, h⟩
    exact ⟨f, allowed, (leaf f _).mp (by simpa [List.replicate_succ] using h)⟩
  · rintro ⟨f, allowed, h⟩
    refine ⟨_, ⟨f, allowed, rfl⟩, ?_⟩
    simpa [List.replicate_succ] using (leaf f (List.replicate extra
      {base with aggregates := [], subqueries := f} ++ lower)).mpr h

end Belay.Sqlite.Model.Resolved
