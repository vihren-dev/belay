module

import Belay.Sqlite.Model.Bags.ArrangeGroupsLaws
import Belay.Sqlite.Model.Bags.BagLaws
import Belay.Sqlite.Model.Bags.DistinctLaws
import Belay.Sqlite.Model.Bags.RankedLaws
import Belay.Sqlite.Model.Bags.TieGroupsApart
import Belay.Sqlite.Model.Bags.WindowListsLaws
import all Belay.Sqlite.Model.Query.Eval.BlockCertificate
import all Belay.Sqlite.Model.Query.Eval.BlockCertificateLaws
import all Belay.Sqlite.Model.Query.Eval.BlockCertificateValidityLaws
import all Belay.Sqlite.Model.Query.Eval.CompoundChoices
import all Belay.Sqlite.Model.Query.Eval.PossibleResults
import all Belay.Sqlite.Model.Query.Eval.PossibleResultsLaws
import all Belay.Sqlite.Model.Query.Eval.QueryEval
import all Belay.Sqlite.Model.Query.Eval.QueryResults
import all Belay.Sqlite.Model.Query.Steps.BlockCertificateValid
import all Belay.Sqlite.Model.Query.Steps.BlockRelationLaws
import all Belay.Sqlite.Model.Query.Steps.GroupCertain
import all Belay.Sqlite.Model.Query.Steps.RankedRun
import all Belay.Sqlite.Model.Query.Steps.RecordChoicesLaws
public import Belay.Sqlite.Model.Query.Eval.BlockCertificate
public import Belay.Sqlite.Model.Query.Eval.BlockCertificateValidityLaws
public import Belay.Sqlite.Model.Query.Eval.CompoundChoices
public import Belay.Sqlite.Model.Query.Eval.QueryResults
public import Belay.Sqlite.Model.Query.Steps.BlockCertificateValid
public import Belay.Sqlite.Model.Query.Steps.BlockRelationLaws
public import Belay.Sqlite.Model.Query.Steps.GroupCertain
public import Belay.Sqlite.Model.Query.Steps.RankedRun

public section

set_option doc.verso true

/-! Soundness and completeness of a block certificate on a bag of source rows. -/

namespace Belay.Sqlite.Model.Resolved

open Belay.Sqlite.Model.Bags

/-- For each context, query, rows and certificates {lit}`c₁` and {lit}`c₂` with the same groups:
the records are the same.
Proof sketch: unfolding {name}`records` shows that it reads the certificate only through the
lookup of a group in {lit}`groups`, which the equality rewrites. -/
theorem records_groups_congr (context : EvalContext) (query : Query) (rows : List (List Value))
    {c₁ c₂ : BlockCertificate} (same : c₁.groups = c₂.groups) :
    records context query rows c₁ = records context query rows c₂ := by
  unfold records BlockCertificate.group
  rw [same]

/-- For each context, query, source rows and certificates {lit}`c₁` and {lit}`c₂` with the same
groups and the same DISTINCT arrangement: the records of the sort are the same.
Proof sketch: unfolding {name}`Query.uniqueRecords` shows the records
({name}`records_groups_congr`) and the DISTINCT field, which the equalities rewrite. -/
theorem Query.uniqueRecords_congr (context : EvalContext) (query : Query)
    (rows : List (List Value)) {c₁ c₂ : BlockCertificate} (same : c₁.groups = c₂.groups)
    (sameDistinct : c₁.distinct = c₂.distinct) :
    query.uniqueRecords context rows c₁ = query.uniqueRecords context rows c₂ := by
  unfold Query.uniqueRecords
  rw [records_groups_congr context query _ same, sameDistinct]

/-- For every list of records the distinct relation permits exactly the bags that arise from
a valid choice of input order. Without DISTINCT the only choice is absent.
Proof sketch: represent a bag arrangement by a permutation of the input records. -/
theorem distinctMeaning_iff (d : Option (List Collation)) (found : List Record)
    (out : Bag Record) :
    distinctMeaning d (Bag.ofList found) out ↔ ∃ a : Option (List Record),
      (∀ xs ∈ a, d.isSome = true ∧ xs.Perm found) ∧ out = Bag.ofList
        (match d with | some cols => distinctRecords cols (a.getD found) | none => found) := by
  cases d with
  | none =>
    exact ⟨fun h => ⟨none, by simp, h⟩, fun ⟨_, _, h⟩ => h⟩
  | some cols =>
    rw [distinctMeaning, Bag.distinct_iff]
    simp only [Bag.firstOfEach_eq]
    constructor
    · rintro ⟨xs, perm, eq⟩
      exact ⟨some xs, fun ys mem => by cases mem; exact ⟨rfl, Bag.ofList_eq_iff.mp perm⟩, eq⟩
    · rintro ⟨a, valid, rfl⟩
      refine ⟨a.getD found, Bag.ofList_eq_iff.mpr ?_, rfl⟩
      cases a with
      | none => exact .refl _
      | some xs => exact (valid xs rfl).2

/-- For every noncompound query, context and list of source rows, if the certificate is valid
on the rows ({name}`BlockCertificate.Valid`), then {name}`Query.blockMeaning` on their bag
permits the certificate's {name}`Query.rankedResults`.
Proof sketch: take its record bag, DISTINCT arrangement and permutation of each tie group. -/
theorem Query.blockMeaning_of_valid {context : EvalContext} {query : Query}
    {rows : GroupRows} {c : BlockCertificate} (simple : query.compound = none)
    (valid : c.Valid context query rows) :
    query.blockMeaning context (Bag.ofList rows) (query.rankedResults context rows c) := by
  let kept := filtered context query rows
  let found := records context query kept c
  let unique := query.uniqueRecords context rows c
  let gs := Ranked.rankLists query.recordOrder unique
  let lists := Ranked.arrangeGroups c.ties gs
  unfold Query.blockMeaning
  rw [Bag.filter_ofList]
  refine ⟨Bag.ofList found, Query.recordsMeaning_of_valid kept (fun e he =>
    (GroupCertificate.valid_iff ..).mpr (valid.1 e he).2.2.2), Bag.ofList unique, ?_, ?_⟩
  · apply (distinctMeaning_iff query.distinct found _).mpr
    exact ⟨c.distinct, fun xs mem => ⟨Option.isSome_iff_exists.mpr (valid.2.1 xs mem).2.1,
      (valid.2.1 xs mem).2.2⟩, by simp only [unique, found, kept, Query.uniqueRecords, simple]; rfl⟩
  · refine ⟨gs.map Bag.ofList, ?_ , (Ranked.windowLists query.offset query.limit lists).map
      Bag.ofList, (Ranked.window_iff ..).mpr ⟨lists, Ranked.arrangeGroups_ofList .., rfl⟩, ?_⟩
    · rw [Ranked.rank_ofList _ query.recordOrder_total query.recordOrder_trans]
      rfl
    · change query.rankedResults context rows c = Ranked.map Prod.fst _
      simp [Query.rankedResults, Ranked.map_groups, lists, gs, unique, Function.comp_def]

/-- For every noncompound query, context and list of source rows, each ranking permitted by
{name}`Query.blockMeaning` on their bag has a certificate with both properties:
- The certificate is valid on the source rows ({name}`BlockCertificate.Valid`).
- Its {name}`Query.rankedResults` equals that ranking.

Proof sketch: recover the group entries and DISTINCT order from their respective relations.
Represent the window by lists with the bags of the sort's tie groups. Distinct tie groups
share no record, so the certificate retrieves the intended list for every group. -/
theorem Query.exists_certificate_of_blockMeaning {context : EvalContext} {query : Query}
    {rows : GroupRows} {out : Ranked (List Value)} (simple : query.compound = none)
    (member : query.blockMeaning context (Bag.ofList rows) out) :
    ∃ c : BlockCertificate, c.Valid context query rows ∧
      query.rankedResults context rows c = out := by
  unfold Query.blockMeaning at member
  rw [Bag.filter_ofList] at member
  obtain ⟨_, hRecords, kept, hDistinct, ranked, hRank, w, hWindow, rfl⟩ := member
  obtain ⟨base, groups, _, _, rfl⟩ := Query.exists_recordCertificate hRecords
  let found := records context query (filtered context query rows) base
  obtain ⟨a, va, eq⟩ := (distinctMeaning_iff query.distinct found kept).mp hDistinct
  let d : BlockCertificate := {base with distinct := a}
  let unique := query.uniqueRecords context rows d
  have rep : kept = Bag.ofList unique := by
    rw [eq]
    unfold unique Query.uniqueRecords
    rw [simple, records_groups_congr context query _ (c₂ := base) (show d.groups = _ from rfl)]
    rfl
  rw [rep, Ranked.rank_ofList _ query.recordOrder_total query.recordOrder_trans] at hRank
  change ranked = _ at hRank
  subst ranked
  obtain ⟨cs, same, rfl⟩ := (Ranked.window_iff ..).mp hWindow
  let c : BlockCertificate := {d with ties := cs}
  have sameRecords := records_groups_congr context query (filtered context query rows)
    (c₁ := c) (c₂ := base) rfl
  have sameUnique : query.uniqueRecords context rows c = unique :=
    Query.uniqueRecords_congr context query rows rfl rfl
  have lookup := Ranked.arrangeGroups_self _ cs (show ∀ g ∈ Ranked.rankLists query.recordOrder unique, g ≠ [] by
      rw [Ranked.rankLists_eq]
      exact Ranked.tieGroups_ne_nil _ _)
    (Ranked.rankLists_apart _ query.recordOrder_total query.recordOrder_trans unique) same
  change Ranked.arrangeGroups cs (Ranked.rankLists query.recordOrder unique) = cs at lookup
  refine ⟨c, ⟨fun e mem => ⟨(groups e mem).1, simple, (groups e mem).2⟩,
    fun xs mem => ⟨simple, Option.isSome_iff_exists.mp (va xs mem).1, sameRecords ▸ (va xs mem).2⟩,
    fun xs mem => ?_⟩, ?_⟩
  · have inBags := List.mem_map_of_mem (f := Bag.ofList) (show xs ∈ cs from mem)
    rw [same] at inBags
    obtain ⟨g, hg, eq⟩ := List.mem_map.mp inBags
    rw [Ranked.rankLists_eq] at hg
    rw [sameUnique]
    exact ⟨g, hg, Bag.ofList_eq_iff.mp eq.symm⟩
  · unfold Query.rankedResults
    rw [sameUnique, show c.ties = cs from rfl, lookup]
    simp [Ranked.map_groups, Function.comp_def]

end Belay.Sqlite.Model.Resolved
