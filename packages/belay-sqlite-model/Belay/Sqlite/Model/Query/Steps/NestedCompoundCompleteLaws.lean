module

import all Belay.Sqlite.Model.Query.Eval.BlockCertificate
import all Belay.Sqlite.Model.Query.Eval.CompoundChoices
import all Belay.Sqlite.Model.Query.Eval.CompoundRows
import all Belay.Sqlite.Model.Query.Eval.CompoundRun
import all Belay.Sqlite.Model.Query.Eval.NestedCompound
import all Belay.Sqlite.Model.Query.Eval.PossibleResults
import all Belay.Sqlite.Model.Query.Eval.QueryResults
import all Belay.Sqlite.Model.Query.Eval.QueryWindow
import all Belay.Sqlite.Model.Query.Eval.QueryWindowLaws
import all Belay.Sqlite.Model.Query.Steps.CompoundFoldLaws
import all Belay.Sqlite.Model.Query.Steps.NestedCompoundSoundLaws
import all Belay.Sqlite.Model.Query.Steps.NestedInputsLaws
import all Belay.Sqlite.Model.Query.Steps.NestedJoinLaws
import all Belay.Sqlite.Model.Query.Steps.NestedMeaningLaws
import all Belay.Sqlite.Model.Query.Steps.NestedRankLaws
import all Belay.Sqlite.Model.Query.Steps.NestedValidityLaws
public import Belay.Sqlite.Model.Query.Eval.BlockCertificate
public import Belay.Sqlite.Model.Query.Eval.CompoundChoices
public import Belay.Sqlite.Model.Query.Eval.NestedCompound
public import Belay.Sqlite.Model.Query.Steps.NestedInputsLaws
public import Belay.Sqlite.Model.Query.Steps.NestedJoinLaws
public import Belay.Sqlite.Model.Query.Steps.NestedMeaningLaws

public section

set_option doc.verso true

/-! Select representatives before choosing the tie groups of a compound. -/

namespace Belay.Sqlite.Model.Resolved
open Bags

/-- For every compound ranking and witnesses of its child rankings, some valid operator
choices and block choices represent the requested result wherever a ranking is available.
Use compound-fold completeness on the actual lists, then choose ties on the fresh records
of those representatives. Either setting of the table-read check is allowed. A missing input
needs only valid choices. -/
theorem Compound.occurrence_complete (ctx : EvalContext) (q : Query) (cmp : Compound)
    (outer : List Value) (ms : List (ND (Ranked (List Value)))) (r : Ranked (List Value))
    (allowed : cmp.occurrenceMeaning ctx q outer ms r)
    {α : Type} (answers : α → List (Option NestedResult))
    (children : ∀ rs, (ms.mapM id : ND _) rs →
      ∃ a, ((answers a).mapM represents : ND _) rs)
    (tableReads : Bool := false) :
    ∃ a block cs, represents (cmp.runOccurrences ctx q outer (answers a) block cs
      tableReads) r := by
  obtain ⟨bound, binds, rs, selected, lengthRs, bag, fold, rank⟩ := allowed
  obtain ⟨a, picked⟩ := children rs selected
  obtain ⟨lengthA, valid, same⟩ := represents_list picked
  have len := lengthA.trans lengthRs
  let terms := numberTerms (compoundOperators cmp.rest) 1
  let read := fun (i : Nat) => ((((answers a).map (·.getD { ending := .may }))[i]?).map
    (·.groups.flatten)).getD []
  have ok : (((answers a).map (·.getD { ending := .may })).all NestedResult.valid) = true := by
    simp only [List.all_map, List.all_eq_true] at *
    intro o mem
    have h := valid o mem
    cases o <;> exact h
  by_cases inputs : (answers a).all (·.any (·.hasRanking)) = true
  · have eqRs := same inputs
    subst rs
    simp only [← operandRows_bag] at fold
    obtain ⟨choices, validCs, rowsEq⟩ :=
      (compoundFoldMeaning_iff cmp.collations read terms.val (read 0) bag).mp fold
    let rows := (combinedRows cmp.collations read CompoundOperator.validChoice
      terms.val choices (read 0, true)).1
    change Bag.ofList rows = bag at rowsEq
    rw [← rowsEq, Bag.map_ofList] at rank
    obtain ⟨block, vg, vd, vt, eqRank⟩ := bound.exists_ties_of_rankWindow rank
    obtain ⟨_, _, eqBound⟩ := Query.bindWindow_some _ _ _ binds
    have order : bound.recordOrder = q.recordOrder := by rw [eqBound]; rfl
    rw [order] at vt
    refine ⟨a, block, terms.property ▸ choices, ?_⟩
    have cancel {x y : List CompoundOperator} (h : x = y) (c : CompoundChoices x) :
        (h.symm ▸ (h ▸ c : CompoundChoices y) : CompoundChoices x) = c := by cases h; rfl
    simp only [runOccurrences, len, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte,
      cancel, pure, represents, Option.mem_some_iff, ok, vg, vd,
      Bool.true_and, List.isEmpty_nil, Option.isNone_none, binds, Option.map_some,
      Option.getD_some, Option.isSome_some, inputs]
    rintro _ rfl
    exact ⟨Bool.and_eq_true_iff.mpr ⟨validCs, vt⟩, fun _ => eqRank⟩
  · refine ⟨a, {}, CompoundChoices.sample _, ?_⟩
    intro x mem
    constructor
    · have h := cmp.valid_runOccurrences_sample ctx q outer _
        (List.all_eq_true.mp valid) (tableReads := tableReads)
      simp only [Option.all_eq_true] at h
      exact h x mem
    · simp [runOccurrences, len, inputs] at mem
      subst x
      cases tableReads <;> simp

end Belay.Sqlite.Model.Resolved
