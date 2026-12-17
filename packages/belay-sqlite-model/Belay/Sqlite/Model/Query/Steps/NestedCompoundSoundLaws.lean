module

import all Belay.Sqlite.Model.Query.Eval.BlockCertificate
import all Belay.Sqlite.Model.Query.Eval.CompoundChoices
import all Belay.Sqlite.Model.Query.Eval.CompoundRows
import all Belay.Sqlite.Model.Query.Eval.CompoundRun
import all Belay.Sqlite.Model.Query.Eval.NestedCompound
import all Belay.Sqlite.Model.Query.Eval.PossibleResults
import all Belay.Sqlite.Model.Query.Eval.QueryResults
import all Belay.Sqlite.Model.Query.Eval.QueryWindow
import all Belay.Sqlite.Model.Query.Steps.CompoundFoldLaws
import all Belay.Sqlite.Model.Query.Steps.NestedInputsLaws
import all Belay.Sqlite.Model.Query.Steps.NestedJoinLaws
import all Belay.Sqlite.Model.Query.Steps.NestedMeaningLaws
import all Belay.Sqlite.Model.Query.Steps.NestedRankLaws
public import Belay.Sqlite.Model.Query.Eval.BlockCertificate
public import Belay.Sqlite.Model.Query.Eval.CompoundChoices
public import Belay.Sqlite.Model.Query.Eval.NestedCompound
public import Belay.Sqlite.Model.Query.Steps.NestedInputsLaws
public import Belay.Sqlite.Model.Query.Steps.NestedJoinLaws
public import Belay.Sqlite.Model.Query.Steps.NestedMeaningLaws

public section

set_option doc.verso true

/-! A compound uses the bags of its chosen child rows and ranks its combined records anew. -/

namespace Belay.Sqlite.Model.Resolved
open Bags

/-- At each operand position the bag of the selected rows is the bag of the selected ranking.
A position without rows gives the empty bag in both projections. Inspect the optional child. -/
theorem operandRows_bag (answers : List (Option NestedResult)) (i : Nat) :
    Bag.ofList ((((answers.map (·.getD { ending := .may }))[i]?).map
      (·.groups.flatten)).getD []) =
      Ranked.toBag ((answers.map resultRank)[i]?.getD []) := by
  simp only [List.getElem?_map, Option.map_map]
  cases answers[i]? with
  | none => exact NestedResult.rows_toBag { ending := .may }
  | some a => cases a with
    | none => exact NestedResult.rows_toBag { ending := .may }
    | some r => exact r.rows_toBag

/-- If all available child choices pass and all child rankings have inputs, every child is
ready to supply its ranking. A missing child fails the second check. -/
theorem ready_inputs (answers : List (Option NestedResult))
    (valid : ((answers.map (·.getD { ending := .may })).all NestedResult.valid) = true)
    (available : answers.all (·.any (·.hasRanking)) = true) :
    answers.all resultReady = true := by
  simp only [List.all_map, List.all_eq_true] at *
  intro a mem
  have v := valid a mem
  have h := available a mem
  cases a with
  | none => contradiction
  | some a => exact Bool.and_eq_true_iff.mpr ⟨v, h⟩

/-- Every checked compound ranking with all its inputs is permitted if the child rankings
are permitted. The operator-fold law admits the selected bag. Ranking its fresh records
then admits the selected window, independently of the compound ending. -/
theorem Compound.occurrence_sound (ctx : EvalContext) (q : Query) (cmp : Compound)
    (outer : List Value) (answers : List (Option NestedResult)) (block : BlockCertificate)
    (cs : CompoundChoices (compoundOperators cmp.rest)) (ms : List (ND (Ranked (List Value))))
    (children : answers.all resultReady = true → (ms.mapM id : ND _) (answers.map resultRank))
    (r : NestedResult) (run : cmp.runOccurrences ctx q outer answers block cs = some r)
    (valid : r.valid = true) (ranking : r.hasRanking = true) :
    cmp.occurrenceMeaning ctx q outer ms r.ranked := by
  unfold runOccurrences at run
  split at run
  · contradiction
  · rename_i len
    simp only [pure, Option.some.injEq] at run
    subst r
    simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at valid ranking
    obtain ⟨bound, binds⟩ := Option.isSome_iff_exists.mp ranking.1
    let terms := numberTerms (compoundOperators cmp.rest) 1
    let read := fun (i : Nat) => (((answers.map (·.getD { ending := .may }))[i]?).map
      (·.groups.flatten)).getD []
    let choices : CompoundChoices (compoundOperators terms.val) := terms.property.symm ▸ cs
    let rows := (combinedRows cmp.collations read CompoundOperator.validChoice
      terms.val choices (read 0, true)).1
    refine ⟨bound, binds, answers.map resultRank, children (ready_inputs _ valid.1.1 ranking.2),
      by simpa using len, Bag.ofList rows, ?_, ?_⟩
    · simp only [← operandRows_bag]
      exact (compoundFoldMeaning_iff cmp.collations read terms.val (read 0) _).mpr
        ⟨choices, valid.1.2, rfl⟩
    · simp only [Bag.map_ofList, NestedResult.ranked, binds, Option.map_some, Option.getD_some]
      exact bound.rankWindow_groups _ block

end Belay.Sqlite.Model.Resolved
