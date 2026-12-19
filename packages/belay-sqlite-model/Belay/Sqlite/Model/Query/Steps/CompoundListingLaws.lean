module

import Belay.Sqlite.Model.Bags.BagLaws
import all Belay.Sqlite.Model.Query.Calm.SingleRanking
import all Belay.Sqlite.Model.Query.Eval.BlockCertificate
import all Belay.Sqlite.Model.Query.Eval.CompoundChoices
import all Belay.Sqlite.Model.Query.Eval.CompoundRows
import all Belay.Sqlite.Model.Query.Eval.ExceptCombineLaws
import all Belay.Sqlite.Model.Query.Eval.NestedCompound
import all Belay.Sqlite.Model.Query.Eval.PossibleResults
import all Belay.Sqlite.Model.Query.Eval.PossibleResultsLaws
import all Belay.Sqlite.Model.Query.Eval.QueryResults
import all Belay.Sqlite.Model.Query.Eval.QueryWindow
import all Belay.Sqlite.Model.Query.Steps.CompoundFoldLaws
import all Belay.Sqlite.Model.Query.Steps.CompoundRelationLaws
import all Belay.Sqlite.Model.Query.Steps.NestedMeaningLaws
import all Belay.Sqlite.Model.Query.Steps.NestedRankLaws
public import Belay.Sqlite.Model.Query.Calm.SingleRanking
public import Belay.Sqlite.Model.Query.Eval.BlockCertificate
public import Belay.Sqlite.Model.Query.Eval.CompoundChoices
public import Belay.Sqlite.Model.Query.Eval.CompoundRows
public import Belay.Sqlite.Model.Query.Eval.NestedCompound
public import Belay.Sqlite.Model.Query.Steps.CompoundFoldLaws
public import Belay.Sqlite.Model.Query.Steps.CompoundRelationLaws
public import Belay.Sqlite.Model.Query.Steps.NestedMeaningLaws

public section

set_option doc.verso true

/-! Single rankings for compound queries and their operands. -/

namespace Belay.Sqlite.Model
open Bags Resolved

/-- When {name}`certainWindow` returns a ranking, the window permits exactly that ranking.
Apply the certainty law to the selected tie groups. -/
theorem Bags.Ranked.window_of_certainWindow {α : Type} [BEq α] [LawfulBEq α]
    (gs : List (List α)) (skip : Nat) (keep : Option Nat) {r : Ranked α}
    (fixed : certainWindow skip keep gs = some r) :
    window skip keep (gs.map Bag.ofList) = pure r := by
  unfold certainWindow at fixed
  split at fixed <;> cases fixed
  exact Certificates.window_of_certain _ _ _ (by assumption)

/-- If every equal pair of rows has identical values, DISTINCT fixes its output bag.
The deterministic DISTINCT law fixes each representative. The input order supplies the
default bag. -/
theorem Resolved.distinctRows_certain (cols : List Collation) (rows : List (List Value))
    (certain : equalRowsIdentical cols rows = true) :
    (Bag.ofList rows).distinct (sameOutput cols) = pure (Bag.ofList (distinctRows cols rows)) := by
  have first : Bag.firstOfEach (sameOutput cols) rows = distinctRows cols rows := by
    rw [Bag.firstOfEach_eq]
    rfl
  rw [← first]
  apply Bag.distinct_ofList
  intro x hx y hy
  refine ⟨?_, fun eq => eq ▸ sameOutput_self cols x⟩
  have single := List.all_eq_true.mp (List.all_eq_true.mp certain x hx) y hy
  intro eq
  simpa [eq] using single

/-- A compound operator whose representative test passes fixes its result bag.
UNION ALL appends both bags. The set operators choose fixed representatives before the
membership test. -/
theorem CompoundOperator.meaning_of_certain (op : CompoundOperator) (cols : List Collation)
    (left right : List (List Value)) (certain : op.keepsCertain cols left right = true) :
    op.meaning cols (Bag.ofList left) (Bag.ofList right) =
      pure (Bag.ofList (op.combine cols left right)) := by
  cases op with
  | unionAll => rw [meaning, Bag.ofList_append]; rfl
  | union =>
    rw [meaning, Bag.ofList_append]
    exact distinctRows_certain cols _ certain
  | intersect | except =>
    simp only [meaning, distinctRows_certain cols left certain, map_pure, Bag.filter_ofList]
    rfl

/-- When the fold returns rows, the fold of the bag meanings permits exactly their bag.
Apply operator certainty before passing its fixed bag to the next operator. -/
theorem Resolved.compoundFoldMeaning_of_certain {β : Type} (cols : List Collation)
    (read : β → List (List Value)) (terms : List (CompoundOperator × β))
    (left out : List (List Value)) (fixed : certainCompoundRows cols read terms left = some out) :
    compoundFoldMeaning cols (fun i => Bag.ofList (read i)) terms (Bag.ofList left) =
      pure (Bag.ofList out) := by
  let test := fun op l r (_ : OperatorChoice op) => op.keepsCertain cols l r
  have fold {ts : List (CompoundOperator × β)} (rows : List (List Value)) (flag : Bool)
      (passed : (combinedRows cols read test ts (CompoundChoices.sample _) (rows, flag)).2) :
      compoundFoldMeaning cols (fun i => Bag.ofList (read i)) ts (Bag.ofList rows) =
        pure (Bag.ofList
          (combinedRows cols read test ts (CompoundChoices.sample _) (rows, flag)).1) ∧
        flag = true := by
    induction ts generalizing rows flag with
    | nil => exact ⟨rfl, passed⟩
    | cons term rest ih =>
      obtain ⟨op, i⟩ := term
      obtain ⟨tail, keep⟩ := ih _ _ passed
      obtain ⟨flagged, certain⟩ := Bool.and_eq_true_iff.mp keep
      exact ⟨by rw [compoundFoldMeaning, op.meaning_of_certain _ _ _ certain, pure_bind]
                exact tail, flagged⟩
  let acc := combinedRows cols read test terms (CompoundChoices.sample _) (left, true)
  change (if acc.2 then some acc.1 else none) = some out at fixed
  split at fixed <;> try contradiction
  cases fixed
  exact (fold left true (by assumption)).1

namespace Resolved

/-- If the children have fixed rankings and the compound test succeeds, the compound
permits exactly the returned ranking. Fold the fixed operand bags, then apply the law
of the bound window to the compound records. -/
theorem Compound.meaning_of_onlyRanking (ctx : EvalContext) (q : Query) (cmp : Compound)
    (outer : List Value) (children : List (ND (Ranked (List Value))))
    (ranks : List (Ranked (List Value))) (hc : (children.mapM id : ND _) = pure ranks)
    {r : Ranked (List Value)} (fixed : cmp.onlyRanking ctx q outer ranks = some r) :
    cmp.occurrenceMeaning ctx q outer children = pure r := by
  obtain ⟨bound, binds, fixed⟩ := Option.bind_eq_some_iff.mp fixed
  simp only [guard] at fixed
  split at fixed <;> try contradiction
  rename_i count
  dsimp only [bind, Option.bind] at fixed
  obtain ⟨rows, combined, fixed⟩ := Option.bind_eq_some_iff.mp fixed
  obtain ⟨win, window, eq⟩ := Option.bind_eq_some_iff.mp fixed
  cases eq
  have fold_ := compoundFoldMeaning_of_certain _ _ _ _ _ combined
  simp only [Bag.ofList_sample] at fold_
  have lengthEq := beq_iff_eq.mp count
  have first : 0 < ranks.length := by omega
  simp only [List.getElem?_eq_getElem first, Option.getD_some] at fold_
  apply ND.ext
  intro out
  simp [occurrenceMeaning, binds, hc, ND.pure_apply, beq_iff_eq.mp count, fold_,
    Query.rankWindowMeaning, Bag.map_ofList, Ranked.rank_ofList _ bound.recordOrder_total
      bound.recordOrder_trans,
    Ranked.window_of_certainWindow _ _ _ window]

end Resolved
end Belay.Sqlite.Model
