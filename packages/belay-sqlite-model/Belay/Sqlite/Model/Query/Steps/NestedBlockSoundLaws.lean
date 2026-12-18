module

public import Belay.Sqlite.Model.Query.Eval.CompoundExecution
public import Belay.Sqlite.Model.Query.Eval.NestedExecution
public import Belay.Sqlite.Model.Query.Eval.QueryEvaluation
public import Belay.Sqlite.Model.Query.Eval.QueryOperations
public import Belay.Sqlite.Model.Query.Eval.QueryOutputs
public import Belay.Sqlite.Model.Query.Steps.NestedLaws
public import Belay.Sqlite.Model.Query.Steps.SourceBagsLaws
import all Belay.Sqlite.Model.Query.Eval.CompoundExecution
import all Belay.Sqlite.Model.Query.Eval.NestedExecution
import all Belay.Sqlite.Model.Query.Eval.PossibleSources
import all Belay.Sqlite.Model.Query.Eval.QueryEvaluation
import all Belay.Sqlite.Model.Query.Eval.QueryOperations
import all Belay.Sqlite.Model.Query.Eval.QueryOutputs
import all Belay.Sqlite.Model.Query.Eval.QueryRulesLaws
import all Belay.Sqlite.Model.Query.Steps.BlockCertainty
import all Belay.Sqlite.Model.Query.Steps.BlockMeaningLaws
import all Belay.Sqlite.Model.Query.Steps.BlockRelationLaws
import all Belay.Sqlite.Model.Query.Steps.CompoundRelationLaws
import all Belay.Sqlite.Model.Query.Steps.NestedLaws
import all Belay.Sqlite.Model.Query.Steps.NestedRankLaws
import all Belay.Sqlite.Model.Query.Steps.PermittedRun
import all Belay.Sqlite.Model.Query.Steps.SourceBagsLaws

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

/-! Construct a block witness after selecting the child witnesses. -/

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

/-! A compound uses the bags of its chosen child rows and ranks its combined records anew. -/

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

/-! Select representatives before choosing the tie groups of a compound. -/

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
