module

import Belay.Core.Nondeterminism
public import Belay.Sqlite.Model.Query.Eval.CompoundExecution
public import Belay.Sqlite.Model.Query.Eval.QueryEvaluation
public import Belay.Sqlite.Model.Query.Eval.QueryOutputs
public import Belay.Sqlite.Model.Query.Eval.QueryRulesLaws
public import Belay.Sqlite.Model.Query.Steps.BlockCertainty
public import Belay.Sqlite.Model.Query.Steps.BlockRelationLaws
public import Belay.Sqlite.Model.Query.Steps.PermittedRun
import Belay.Sqlite.Model.Bags.ArrangeLaws
import Belay.Sqlite.Model.Bags.BagLaws
import Belay.Sqlite.Model.Bags.CollectionLaws
import Belay.Sqlite.Model.Bags.DistinctLaws
import Belay.Sqlite.Model.Bags.WindowResultsLaws
import all Belay.Sqlite.Model.Query.Eval.CompoundExecution
import all Belay.Sqlite.Model.Query.Eval.GroupPartitionLaws
import all Belay.Sqlite.Model.Query.Eval.PossibleResultsLaws
import all Belay.Sqlite.Model.Query.Eval.PossibleSources
import all Belay.Sqlite.Model.Query.Eval.QueryEvaluation
import all Belay.Sqlite.Model.Query.Eval.QueryOutputs
import all Belay.Sqlite.Model.Query.Eval.QueryRulesLaws
import all Belay.Sqlite.Model.Query.Steps.BlockCertainty
import all Belay.Sqlite.Model.Query.Steps.BlockRelationLaws
import all Belay.Sqlite.Model.Query.Steps.GroupCertaintyLaws
import all Belay.Sqlite.Model.Query.Steps.GroupCertificateLaws
import all Belay.Sqlite.Model.Query.Steps.GroupLaws
import all Belay.Sqlite.Model.Query.Steps.GroupReaderLaws
import all Belay.Sqlite.Model.Query.Steps.PermittedRun

public section

set_option doc.verso true

/-! Different groups choose independently. Each permitted record bag has a block certificate. -/

namespace Belay.Sqlite.Model.Resolved

open Belay.Sqlite.Model.Bags

/-- For each context, query, block certificate and list of rows, if each group entry of the
certificate is valid for its group ({name}`GroupCertificate.valid`): the certificate that the
block certificate gives for the list ({name}`BlockCertificate.group`) is valid for the list.
Proof sketch: a list without an entry gets the default certificate, which is valid; a list with
an entry gets the first entry for it, which is valid by the hypothesis. -/
theorem BlockCertificate.group_valid {context : EvalContext} {query : Query}
    {certificate : BlockCertificate}
    (entries : ∀ entry ∈ certificate.groups, entry.2.valid context query entry.1 = true)
    (group : List (List Value)) : (certificate.group group).valid context query group = true := by
  unfold BlockCertificate.group
  cases found : certificate.groups.lookup group with
  | none => exact rfl
  | some choice => exact entries _ (mem_of_lookup_eq_some found)

/-- On an aggregate query over any list of kept rows, the record relation chooses one
optional record for each group and drops the groups that HAVING removes.
Proof sketch: the evaluator groups represent the bag partition. Apply bag traversal to
that representative. -/
private theorem aggregate_recordsMeaning (context : EvalContext) {query : Query}
    (agg : query.aggregate = true) (kept : GroupRows) :
    query.recordsMeaning context (Bag.ofList kept) =
      (fun xs : List (Option Record) => Bag.ofList (xs.filterMap id)) <$>
        (queryGroups context query kept).mapM
          (fun g => query.groupMeaning context (Bag.ofList g)) := by
  have groupsEq : groupsMeaning context query (Bag.ofList kept) =
      pure (Bag.ofList ((queryGroups context query kept).map Bag.ofList)) := by
    unfold groupsMeaning queryGroups
    split
    · rfl
    · rw [groupBy_ofList_groups]
  simp only [Query.recordsMeaning, agg, ite_true, groupsEq, pure_bind, Bag.traverse_ofList,
    List.mapM_map, Functor.map_map, Function.comp_def, Bag.filterMap_ofList]

/-- The group outcomes permitted on a list of distinct groups are exactly those obtained
by choosing a valid certificate for each group. The assignment has no restriction outside the
list. Proof sketch: each group has a valid witness by completeness, and soundness verifies
each witness. Distinct groups can be used as keys in {name}`ND.mapM_iff_choices`. -/
private theorem groupValues_iff (context : EvalContext) (query : Query) {groups : List GroupRows}
    (distinct : groups.Nodup) (vs : List (Option Record)) :
    groups.mapM (fun g => query.groupMeaning context (Bag.ofList g)) vs ↔
      ∃ pick : GroupRows → GroupCertificate,
        (∀ g ∈ groups, (pick g).Valid context query g) ∧
        vs = groups.map fun g => query.groupOutcome context g (pick g) := by
  letI : Inhabited GroupCertificate := ⟨{}⟩
  refine ND.mapM_iff_choices id (fun g w => GroupCertificate.Valid context query g w)
    (query.groupOutcome context) ?_ (by simpa using distinct) vs
  intro g out
  exact ⟨fun member => by
    obtain ⟨w, v, e⟩ := Query.exists_groupCertificate member
    exact ⟨w, v, e.symm⟩, fun ⟨w, v, e⟩ => e ▸ Query.groupMeaning_of_valid v⟩

/-- The record relation permits the records of any block certificate whose group entries
are valid. This holds for every list of kept rows. Proof sketch: each group gives a
permitted outcome. A plain query maps the rows without reading a choice. -/
theorem Query.recordsMeaning_of_valid {context : EvalContext} {query : Query}
    (kept : GroupRows) {c : BlockCertificate}
    (valid : ∀ entry ∈ c.groups, entry.2.valid context query entry.1 = true) :
    query.recordsMeaning context (Bag.ofList kept) (Bag.ofList (records context query kept c)) := by
  cases h : query.aggregate with
  | false => simp [Query.recordsMeaning, records_of_not_aggregate h, h]
  | true =>
    rw [aggregate_recordsMeaning context h]
    let groups := queryGroups context query kept
    let pick := c.group
    refine ⟨groups.map (fun g => query.groupOutcome context g (pick g)), ?_, ?_⟩
    · apply (groupValues_iff context query (groups := groups) (queryGroups_nodup ..) _).mpr
      exact ⟨pick, fun g _ => (GroupCertificate.valid_iff ..).mp
        (BlockCertificate.group_valid valid g),
        rfl⟩
    · change Bag.ofList (records context query kept c) = Bag.ofList _
      rw [List.filterMap_map]
      simp only [records, h, ite_true]
      rfl

/-- For every query, context and list of kept rows, each bag permitted by
{name}`Query.recordsMeaning` has a block certificate with these properties:
- For each group entry the query has aggregates, the entry names a group of {name}`queryGroups`,
  and the entry is valid for that group ({name}`GroupCertificate.Valid`).
  An empty list of entries imposes no condition on the query.
- The certificate has no DISTINCT arrangement.
- Its list of tie arrangements is empty.
- The bag of its {name}`records` equals the permitted bag.

Proof sketch: choose one witness at each distinct group and store it under that group. -/
theorem Query.exists_recordCertificate {context : EvalContext} {query : Query}
    {kept : GroupRows} {out : Bag Record} (permitted : query.recordsMeaning context
      (Bag.ofList kept) out) : ∃ c : BlockCertificate,
      (∀ entry ∈ c.groups, query.aggregate = true ∧ entry.1 ∈ queryGroups context query kept ∧
        entry.2.Valid context query entry.1) ∧ c.distinct = none ∧ c.ties = [] ∧
        Bag.ofList (records context query kept c) = out := by
  cases agg : query.aggregate with
  | false =>
    refine ⟨{}, by simp, rfl, rfl, ?_⟩
    simp [Query.recordsMeaning, agg] at permitted
    rw [records_of_not_aggregate agg]
    exact permitted.symm
  | true =>
    rw [aggregate_recordsMeaning context agg] at permitted
    obtain ⟨vs, hv, rfl⟩ := permitted
    let groups := queryGroups context query kept
    obtain ⟨pick, valid, rfl⟩ := (groupValues_iff context query (groups := groups)
      (queryGroups_nodup ..) vs).mp hv
    let cert : BlockCertificate := { groups := groups.zip (groups.map pick) }
    refine ⟨cert, ?_, rfl, rfl, ?_⟩
    · rintro ⟨g, w⟩ m
      have ing := (List.of_mem_zip m).1
      have atKey := lookup_zip_of_nodup (queryGroups_nodup ..) _ m
      rw [lookup_zip_map pick ing] at atKey
      cases atKey
      exact ⟨rfl, ing, valid _ ing⟩
    · simp only [records, agg, ite_true, List.filterMap_map]
      apply congrArg Bag.ofList
      have values : groups.map (fun g => query.groupOutcome context g (cert.group g)) =
          groups.map (fun g => query.groupOutcome context g (pick g)) := by
        apply List.map_congr_left
        intro g m
        have readBack : cert.group g = pick g := by
          unfold BlockCertificate.group cert
          rw [lookup_zip_map pick m]
          rfl
        rw [readBack]
      have eq := congrArg (List.filterMap id) values
      simpa only [List.filterMap_map, Function.comp_apply, Function.comp_def, id_eq, groups,
        Query.groupOutcome] using eq

/-- When all group readers are certain, the record relation permits just the bag of the
default records. Proof sketch: every group has its default outcome, and the empty certificate
attains that outcome in every group. -/
theorem Query.recordsMeaning_of_certain {context : EvalContext} {query : Query} {kept : GroupRows}
    (certain : recordsCertain context query kept = true) :
    query.recordsMeaning context (Bag.ofList kept) =
      pure (Bag.ofList (records context query kept)) := by
  refine ND.ext fun out => ⟨?_, ?_⟩
  · intro member
    cases agg : query.aggregate with
    | false => simpa [Query.recordsMeaning, records_of_not_aggregate agg, agg] using member
    | true =>
      rw [aggregate_recordsMeaning context agg] at member
      obtain ⟨vs, hv, rfl⟩ := member
      have each := mapM_determined (fun g => query.groupOutcome context g {}) (fun g m _ h =>
        Query.groupMeaning_of_certain (List.all_eq_true.mp (by
          simpa [recordsCertain, recordsCertainOf, agg] using certain) g m) h) hv
      rw [each]
      simp only [records, Query.groupOutcome, agg, ite_true, List.filterMap_map]
      rfl
  · rintro rfl
    exact Query.recordsMeaning_of_valid (c := {}) kept (by simp)

/-! Soundness and completeness of a block certificate on a bag of source rows. -/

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
