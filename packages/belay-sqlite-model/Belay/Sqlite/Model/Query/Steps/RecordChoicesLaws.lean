module

import Belay.Sqlite.Model.Bags.FilterMapLaws
import Belay.Sqlite.Model.Bags.TraverseLaws
import all Belay.Sqlite.Model.Query.Eval.BlockCertificate
import all Belay.Sqlite.Model.Query.Eval.BlockCertificateValidityLaws
import all Belay.Sqlite.Model.Query.Eval.GroupsPairwiseLaws
import all Belay.Sqlite.Model.Query.Eval.QueryEval
import all Belay.Sqlite.Model.Query.Eval.QueryResults
import all Belay.Sqlite.Model.Query.Steps.BlockCertificateValid
import all Belay.Sqlite.Model.Query.Steps.BlockRelationLaws
import all Belay.Sqlite.Model.Query.Steps.GroupCertain
import all Belay.Sqlite.Model.Query.Steps.GroupCertaintyLaws
import all Belay.Sqlite.Model.Query.Steps.GroupCertificateLaws
import all Belay.Sqlite.Model.Query.Steps.GroupInputsLaws
import all Belay.Sqlite.Model.Query.Steps.GroupPartitionLaws
import all Belay.Sqlite.Model.Query.Steps.KeyedEntriesLaws
import all Belay.Sqlite.Model.Query.Steps.ReaderChoicesLaws
public import Belay.Sqlite.Model.Query.Eval.BlockCertificate
public import Belay.Sqlite.Model.Query.Eval.BlockCertificateValidityLaws
public import Belay.Sqlite.Model.Query.Eval.QueryEval
public import Belay.Sqlite.Model.Query.Eval.QueryResults
public import Belay.Sqlite.Model.Query.Steps.BlockCertificateValid
public import Belay.Sqlite.Model.Query.Steps.BlockRelationLaws
public import Belay.Sqlite.Model.Query.Steps.GroupCertain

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

end Belay.Sqlite.Model.Resolved
