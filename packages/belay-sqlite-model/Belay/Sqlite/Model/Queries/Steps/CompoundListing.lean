import Belay.Sqlite.Model.Queries.Evaluation.SingleRanking
import Belay.Sqlite.Model.Queries.Steps.NestedMeaning
import Belay.Sqlite.Model.Queries.Evaluation.ExceptCombineLaws

set_option doc.verso true

namespace Belay.Sqlite.Model
open Bags Resolved

/-- If {name}`wholeWindow` returns a ranking, the window permits exactly that ranking.
Induct over the groups. Each selected group contributes its whole bag. -/
theorem Bags.Ranked.window_of_wholeWindow {α : Type} (gs : Ranked α) (skip : Nat)
    (keep : Option Nat) {r : Ranked α} (fixed : wholeWindow skip keep gs = some r) :
    window skip keep gs = pure r := by
  induction gs generalizing skip keep r with
  | nil => cases fixed; rfl
  | cons g gs ih =>
    rw [wholeWindow.eq_def] at fixed
    rw [window.eq_def]
    dsimp only at fixed ⊢
    split at fixed <;> rename_i cut
    · simpa only [cut, ↓reduceIte] using ih _ _ fixed
    simp only [cut, ↓reduceIte]
    cases keep with
    | none =>
      dsimp only at fixed ⊢
      split at fixed <;> cases fixed
      simp_all [Bag.take_of_card_le]
    | some n =>
      cases n with
      | zero => cases fixed; rfl
      | succ n =>
        dsimp only at fixed ⊢
        split at fixed <;> try cases fixed
        rename_i fits
        obtain ⟨tail, ht, rfl⟩ := Option.map_eq_some_iff.mp fixed
        simp [fits.1, Nat.min_eq_right fits.2, Bag.take_of_card_le, ih _ _ ht]

/-- If every equal pair of rows has identical values, DISTINCT fixes its output bag.
The deterministic DISTINCT law fixes each representative. The input order supplies the
default bag. -/
theorem Resolved.distinctRows_certain (cols : List Collation) (rows : List (List Value))
    (certain : equalRowsIdentical cols rows = true) :
    (Bag.ofList rows).distinct (sameOutput cols) = pure (Bag.ofList (distinctRows cols rows)) := by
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
  | unionAll => rfl
  | union => exact distinctRows_certain cols _ certain
  | intersect | except =>
    simp only [meaning, distinctRows_certain cols left certain, map_pure]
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
    Query.rankWindowMeaning, Bag.map_ofList, Ranked.rank_ofList _ bound.recordOrder_total bound.recordOrder_trans,
    Ranked.window_of_wholeWindow _ _ _ window]

end Resolved
end Belay.Sqlite.Model
