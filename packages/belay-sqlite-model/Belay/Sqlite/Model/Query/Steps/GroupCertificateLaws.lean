module

import all Belay.Sqlite.Model.Query.Eval.BlockCertificate
import all Belay.Sqlite.Model.Query.Eval.BlockCertificateValidityLaws
import all Belay.Sqlite.Model.Query.Eval.GroupRow
import all Belay.Sqlite.Model.Query.Eval.QueryEval
import all Belay.Sqlite.Model.Query.Eval.QueryResults
import all Belay.Sqlite.Model.Query.Steps.AggregateChoiceLaws
import all Belay.Sqlite.Model.Query.Steps.AggregateChoicesLaws
import all Belay.Sqlite.Model.Query.Steps.BlockCertificateValid
import all Belay.Sqlite.Model.Query.Steps.BlockRelationLaws
import all Belay.Sqlite.Model.Query.Steps.GroupCertain
import all Belay.Sqlite.Model.Query.Steps.GroupCertificateReadersLaws
import all Belay.Sqlite.Model.Query.Steps.GroupInputsLaws
import all Belay.Sqlite.Model.Query.Steps.GroupReaderLaws
import all Belay.Sqlite.Model.Query.Steps.KeyedEntriesLaws
import all Belay.Sqlite.Model.Query.Steps.ReaderChoicesLaws
public import Belay.Sqlite.Model.Query.Eval.BlockCertificate
public import Belay.Sqlite.Model.Query.Eval.BlockCertificateValidityLaws
public import Belay.Sqlite.Model.Query.Eval.GroupRow
public import Belay.Sqlite.Model.Query.Eval.QueryEval
public import Belay.Sqlite.Model.Query.Eval.QueryResults
public import Belay.Sqlite.Model.Query.Steps.AggregateChoicesLaws
public import Belay.Sqlite.Model.Query.Steps.BlockCertificateValid
public import Belay.Sqlite.Model.Query.Steps.BlockRelationLaws
public import Belay.Sqlite.Model.Query.Steps.GroupCertain
public import Belay.Sqlite.Model.Query.Steps.GroupCertificateReadersLaws
public import Belay.Sqlite.Model.Query.Steps.GroupInputsLaws
public import Belay.Sqlite.Model.Query.Steps.GroupReaderLaws

public section

set_option doc.verso true

/-! The independent readers permit exactly the outcomes of valid group certificates. -/

namespace Belay.Sqlite.Model.Resolved

open Belay.Sqlite.Model.Bags

/-- For each group, a list of shared call values is permitted exactly when some assignment
of valid choices gives those values in call order. Choices outside the calls are unrestricted.
Proof sketch: {name}`ND.mapM_iff_choices` applies because the shared calls are distinct. -/
theorem callValues_iff (context : EvalContext) (rows : GroupRows) (query : Query)
    (vs : List Value) :
    query.groupCalls.mapM (fun a => callMeaning context a (Bag.ofList rows)) vs ↔
      ∃ pick : Aggregate → CallChoice,
        (∀ a ∈ query.groupCalls, (pick a).valid context rows a = true) ∧
        vs = query.groupCalls.map fun a => a.eval context rows (pick a) := by
  letI : Inhabited CallChoice := ⟨{}⟩
  refine ND.mapM_iff_choices (f := fun a => callMeaning context a (Bag.ofList rows))
    id (fun a w => CallChoice.valid context rows a w = true)
    (fun a w => Aggregate.eval context rows w a) ?_ ?_ vs
  · intro a v
    exact (callMeaning_iff context rows a v).trans <| exists_congr fun _ =>
      and_congr_right fun _ => eq_comm
  · rw [List.map_id]; exact nodup_eraseDups _

/-- A list of result values is permitted exactly when valid choices at each column position
produce that list in order. Other positions are unrestricted. Proof sketch: each position is
distinct, so apply {name}`ND.mapM_iff_choices` with {name}`columnMeaning_iff`. -/
theorem columnValues_iff (context : EvalContext) (query : Query) (readers : EvalContext)
    (rows : GroupRows) (vs : List Value) :
    query.columns.zipIdx.mapM (fun p => columnMeaning context readers (Bag.ofList rows) p.1) vs ↔
      ∃ pick : Nat → ColumnChoice,
        (∀ p ∈ query.columns.zipIdx, validColumn context rows p.1 (pick p.2) = true) ∧
        vs = query.columns.zipIdx.map fun p =>
          readColumn context query readers rows p (pick p.2) := by
  letI : Inhabited CallChoice := ⟨{}⟩
  refine ND.mapM_iff_choices (f := fun p : Output × Nat =>
      columnMeaning context readers (Bag.ofList rows) p.1) Prod.snd
    (fun p w => validColumn context rows p.1 w = true) (readColumn context query readers rows)
    ?_ ?_ vs
  · exact columnMeaning_iff context query readers rows
  · rw [List.zipIdx_map_snd]; exact List.nodup_range' _

/-- A list of sort values is permitted exactly when valid choices at each sort position
give those values in order. Other positions are unrestricted. Proof sketch: use the distinct
positions and the individual reader law {name}`termMeaning_iff`. -/
theorem termValues_iff (context : EvalContext) (query : Query) (readers : EvalContext)
    (rows : GroupRows) (vs : List Value) :
    query.orderBy.zipIdx.mapM (fun p => termMeaning readers (Bag.ofList rows) p.1) vs ↔
      ∃ pick : Nat → Option (List Value),
        (∀ p ∈ query.orderBy.zipIdx, validTerm rows p.1 (pick p.2) = true) ∧
        vs = query.orderBy.zipIdx.map fun p =>
          readTerm context query readers rows p.1 (pick p.2) := by
  refine ND.mapM_iff_choices (f := fun p : SortTerm × Nat =>
      termMeaning readers (Bag.ofList rows) p.1) Prod.snd
    (fun p w => validTerm rows p.1 w = true) (fun p => readTerm context query readers rows p.1)
    ?_ ?_ vs
  · exact fun p => termMeaning_iff context query readers rows p.1
  · rw [List.zipIdx_map_snd]; exact List.nodup_range' _

/-- For each query, context and list of group rows, if a certificate is valid for this group
({name}`GroupCertificate.Valid`), then {name}`Query.groupMeaning` on the bag of the rows
permits its {name}`Query.groupOutcome`.
Proof sketch: apply the law of each reader to its entry and assemble the columns and terms
in query order. -/
theorem Query.groupMeaning_of_valid {context : EvalContext} {query : Query} {rows : GroupRows}
    {c : GroupCertificate} (valid : c.Valid context query rows) :
    query.groupMeaning context (Bag.ofList rows) (query.groupOutcome context rows c) := by
  letI : Inhabited CallChoice := ⟨{}⟩
  obtain ⟨vc, vv, vo, vh⟩ := valid_readers valid
  refine ⟨query.groupCalls.map (fun a => a.eval context rows (c.call a)), ?_, ?_⟩
  · apply (callValues_iff ..).mpr
    exact ⟨c.call, fun a _ => vc a, rfl⟩
  dsimp only
  rw [readersContext_map]
  let readers := query.groupContext context rows c
  let cols := query.columns.zipIdx.map fun p => readColumn context query readers rows p
    (c.columnCall p.2, c.columnRows.lookup p.2)
  let terms := query.orderBy.zipIdx.map fun p => readTerm context query readers rows p.1
    (c.orderRows.lookup p.2)
  refine ⟨((cols, terms), readHaving context query readers rows c.havingRow),
    ⟨⟨?_, ?_⟩, ?_⟩, outcome_readers ..⟩
  · apply (columnValues_iff ..).mpr
    exact ⟨fun i => (c.columnCall i, c.columnRows.lookup i), vv, rfl⟩
  · apply (termValues_iff ..).mpr
    exact ⟨(c.orderRows.lookup ·), vo, rfl⟩
  · exact (havingMeaning_iff ..).mpr ⟨_, vh, rfl⟩

/-- Reading stored entries at their keys reproduces the chosen values, including the shared
values available to HAVING and ORDER BY. Proof sketch: each call and each index has one key.
The column or term ignores the fields that it cannot read. -/
theorem outcome_ofReaders (context : EvalContext) (query : Query) (rows : GroupRows)
    (calls : Aggregate → CallChoice) (cols : Nat → ColumnChoice)
    (orders : Nat → Option (List Value)) (having : Option (List Value)) :
    let readers := query.readersContext context (query.groupCalls.map fun a => a.eval context rows
      (calls a))
    query.groupOutcome context rows (GroupCertificate.ofReaders query calls cols orders having) =
      query.readersOutcome
        ((query.columns.zipIdx.map (fun p => readColumn context query readers rows p (cols p.2)),
          query.orderBy.zipIdx.map (fun p => readTerm context query readers rows p.1 (orders p.2))),
          readHaving context query readers rows having) := by
  intro readers
  let c := GroupCertificate.ofReaders query calls cols orders having
  have ctx : query.groupContext context rows c = readers := by
    unfold readers
    rw [readersContext_map]
    unfold Query.groupContext
    congr 1
    refine List.map_congr_left fun a m => ?_
    have h := lookup_zip_map calls (keys := query.groupCalls) (List.mem_eraseDups.mpr m)
    have pairs := List.zip_map' (f := id) (g := calls) (l := query.groupCalls)
    rw [List.map_id] at pairs
    rw [pairs] at h
    exact congrArg (fun w : CallChoice => a.eval context rows w)
      (congrArg (·.getD {}) h)
  rw [outcome_readers, ctx]
  congr 3
  · refine List.map_congr_left fun p m => ?_
    have nd : (query.columns.zipIdx.map Prod.snd).Nodup := by
      rw [List.zipIdx_map_snd]; exact List.nodup_range' _
    have h₁ := lookup_keyedEntries (entry := fun p => columnCallEntry (p, cols p.2)) nd m
    have h₂ := lookup_keyedEntries (entry := fun p => columnRowEntry (p, cols p.2)) nd m
    rcases p with ⟨_ | _, i⟩
    · simp only [readColumn, GroupCertificate.ofReaders, h₂]; rfl
    · simp only [readColumn, GroupCertificate.columnCall, GroupCertificate.ofReaders, h₁]; rfl
  · refine List.map_congr_left fun p m => ?_
    have nd : (query.orderBy.zipIdx.map Prod.snd).Nodup := by
      rw [List.zipIdx_map_snd]; exact List.nodup_range' _
    have h := lookup_keyedEntries (entry := fun p => termRowEntry (p, orders p.2)) nd m
    rcases p with ⟨⟨_ | _, _, _⟩, i⟩
    · simp only [readTerm, GroupCertificate.ofReaders, h]; rfl
    · rfl

/-- Each permitted group outcome comes from one valid group certificate.
Proof sketch: obtain the independent choices for the calls and readers, then store each at
its key. Their validity and the evaluated record follow from the lookup laws. -/
theorem Query.exists_groupCertificate {context : EvalContext} {query : Query} {rows : GroupRows}
    {out : Option Record} (permitted : query.groupMeaning context (Bag.ofList rows) out) :
    ∃ c : GroupCertificate, c.Valid context query rows ∧
      query.groupOutcome context rows c = out := by
  obtain ⟨values, callPermits, ⟨⟨vs, ts⟩, keep⟩, ⟨⟨v, t⟩, h⟩, rfl⟩ := permitted
  obtain ⟨calls, hc, rfl⟩ := (callValues_iff ..).mp callPermits
  obtain ⟨cols, hv, rfl⟩ := (columnValues_iff context query _ rows vs).mp v
  obtain ⟨terms, ho, rfl⟩ := (termValues_iff context query _ rows ts).mp t
  obtain ⟨having, hh, rfl⟩ := (havingMeaning_iff context query _ rows keep).mp h
  exact ⟨_, valid_ofReaders hc hv ho hh, outcome_ofReaders ..⟩

end Belay.Sqlite.Model.Resolved
