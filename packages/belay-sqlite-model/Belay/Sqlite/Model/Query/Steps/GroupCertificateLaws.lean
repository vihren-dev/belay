module

import Belay.Core.Nondeterminism
public import Belay.Sqlite.Model.Query.Eval.QueryEvaluation
public import Belay.Sqlite.Model.Query.Eval.QueryOperations
public import Belay.Sqlite.Model.Query.Eval.QueryOutputs
public import Belay.Sqlite.Model.Query.Eval.QueryRulesLaws
public import Belay.Sqlite.Model.Query.Steps.AggregateChoiceLaws
public import Belay.Sqlite.Model.Query.Steps.BlockCertainty
public import Belay.Sqlite.Model.Query.Steps.BlockRelationLaws
public import Belay.Sqlite.Model.Query.Steps.GroupLaws
public import Belay.Sqlite.Model.Query.Steps.GroupReaderLaws
import all Belay.Sqlite.Model.Query.Eval.QueryEvaluation
import all Belay.Sqlite.Model.Query.Eval.QueryOperations
import all Belay.Sqlite.Model.Query.Eval.QueryOutputs
import all Belay.Sqlite.Model.Query.Eval.QueryRulesLaws
import all Belay.Sqlite.Model.Query.Steps.AggregateChoiceLaws
import all Belay.Sqlite.Model.Query.Steps.BlockCertainty
import all Belay.Sqlite.Model.Query.Steps.BlockRelationLaws
import all Belay.Sqlite.Model.Query.Steps.GroupLaws
import all Belay.Sqlite.Model.Query.Steps.GroupReaderLaws

public section

set_option doc.verso true

/-! Store group readers in a certificate and recover their values and validity. -/

namespace Belay.Sqlite.Model.Resolved

open Belay.Sqlite.Model.Bags

/-- Store one choice for each shared aggregate call and for each reader that can use it.
Sort terms that name an output column already read the selected output. -/
def GroupCertificate.ofReaders (query : Query) (calls : Aggregate → CallChoice)
    (cols : Nat → ColumnChoice) (orders : Nat → Option (List Value))
    (having : Option (List Value)) :
    GroupCertificate where
  calls := query.groupCalls.map fun a => (a, calls a)
  columns := keyedEntries Prod.snd (fun p => columnCallEntry (p, cols p.2)) query.columns.zipIdx
  columnRows := keyedEntries Prod.snd (fun p => columnRowEntry (p, cols p.2)) query.columns.zipIdx
  orderRows := keyedEntries Prod.snd (fun p => termRowEntry (p, orders p.2)) query.orderBy.zipIdx
  havingRow := having

/-- For every query and group, storing the choices gives a valid group certificate if
- each shared call has a valid choice,
- each column and sort term has a valid choice at its position, and
- the HAVING row is valid for the condition.

Choices outside those calls and positions impose no condition.
Proof sketch: each entry comes from a column, term or call of the query. -/
theorem valid_ofReaders {context : EvalContext} {query : Query} {rows : GroupRows}
    {calls : Aggregate → CallChoice} {cols : Nat → ColumnChoice}
    {orders : Nat → Option (List Value)} {having : Option (List Value)}
    (hc : ∀ a ∈ query.groupCalls, (calls a).valid context rows a = true)
    (hv : ∀ p ∈ query.columns.zipIdx, validColumn context rows p.1 (cols p.2) = true)
    (ho : ∀ p ∈ query.orderBy.zipIdx, validTerm rows p.1 (orders p.2) = true)
    (hh : validHaving rows query.having having = true) :
    (GroupCertificate.ofReaders query calls cols orders having).Valid context query rows := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro entry mem
    obtain ⟨a, m, rfl⟩ := List.mem_map.mp mem
    exact ⟨List.mem_eraseDups.mp m, (CallChoice.valid_iff ..).mp (hc a m)⟩
  · rintro ⟨i, c⟩ mem
    obtain ⟨⟨_ | a, j⟩, m, rfl, e⟩ := mem_keyedEntries.mp mem
    · cases e
    · cases e
      exact ⟨a, getElem?_of_mem_zipIdx m, (CallChoice.valid_iff ..).mp (hv _ m)⟩
  · rintro ⟨i, row⟩ mem
    obtain ⟨⟨e | _, j⟩, m, rfl, h⟩ := mem_keyedEntries.mp mem
    · change (cols j).2 = some row at h
      have ok : (cols j).2.all rows.contains = true := hv _ m
      exact ⟨⟨e, getElem?_of_mem_zipIdx m⟩, by simpa [h] using ok⟩
    · cases h
  · intro row mem
    change having = some row at mem
    cases cond : query.having with
    | none => simp [validHaving, cond, mem] at hh
    | some e => exact ⟨⟨_, rfl⟩, by simpa [validHaving, cond, mem] using hh⟩
  · rintro ⟨i, row⟩ mem
    obtain ⟨⟨⟨e | _, dir, coll⟩, j⟩, m, rfl, h⟩ := mem_keyedEntries.mp mem
    · change orders j = some row at h
      have ok : (orders j).all rows.contains = true := ho _ m
      exact ⟨⟨_, e, getElem?_of_mem_zipIdx m, rfl⟩, by simpa [h] using ok⟩
    · cases h

/-- The evaluator forms its group result from the independently chosen column, sort and
HAVING values. Proof sketch: unfold the record and look up the projected sort columns. -/
theorem outcome_readers (context : EvalContext) (query : Query) (rows : GroupRows)
    (c : GroupCertificate) :
    let readers := query.groupContext context rows c
    query.groupOutcome context rows c = query.readersOutcome
      ((query.columns.zipIdx.map (fun p => readColumn context query readers rows p
          (c.columnCall p.2, c.columnRows.lookup p.2)),
        query.orderBy.zipIdx.map (fun p => readTerm context query readers rows p.1
          (c.orderRows.lookup p.2))), readHaving context query readers rows c.havingRow) := by
  intro readers
  have output : (query.groupRecord context rows c).1 = query.columns.zipIdx.map
      (fun p => readColumn context query readers rows p
        (c.columnCall p.2, c.columnRows.lookup p.2)) := by
    refine List.map_congr_left ?_
    rintro ⟨_ | _, _⟩ _ <;> rfl
  unfold Query.groupOutcome Query.readersOutcome
  change (if readHaving context query readers rows c.havingRow then _ else _) = _
  split
  · apply congrArg some
    apply Prod.ext
    · exact output
    · unfold Query.sortValues
      rw [List.zipWith_map_right, List.zipWith_self]
      refine List.map_congr_left ?_
      rintro ⟨⟨_ | _, _, _⟩, i⟩ _
      · rfl
      · exact congrArg (fun xs : List Value => xs.getD _ .null) output
  · rfl

/-- Reading a valid group certificate gives
- a valid choice for each shared aggregate call,
- a valid call or row for each result column,
- a valid row choice for each sort term, and
- a valid HAVING choice for the condition.
Proof sketch: a lookup either gives the default or an entry whose validity follows from
{name}`GroupCertificate.Valid`. -/
theorem valid_readers {context : EvalContext} {query : Query} {rows : GroupRows}
    {c : GroupCertificate} (ok : c.Valid context query rows) :
    (∀ a, (c.call a).valid context rows a = true) ∧
    (∀ p ∈ query.columns.zipIdx, validColumn context rows p.1
      (c.columnCall p.2, c.columnRows.lookup p.2) = true) ∧
    (∀ p ∈ query.orderBy.zipIdx, validTerm rows p.1 (c.orderRows.lookup p.2) = true) ∧
    validHaving rows query.having c.havingRow = true := by
  obtain ⟨calls, cols, bare, having, orders⟩ := ok
  refine ⟨fun a => ?_, fun p m => ?_, fun p m => ?_, ?_⟩
  · unfold GroupCertificate.call
    cases h : c.calls.lookup a with
    | none => rfl
    | some v => exact (CallChoice.valid_iff ..).mpr (calls _ (mem_of_lookup_eq_some h)).2
  · rcases p with ⟨_ | a, i⟩
    · change (c.columnRows.lookup i).all rows.contains = true
      cases h : c.columnRows.lookup i with
      | none => rfl
      | some r => simpa using (bare _ (mem_of_lookup_eq_some h)).2
    · change ((c.columns.lookup i).getD {}).valid context rows a = true
      cases h : c.columns.lookup i with
      | none => rfl
      | some v =>
        obtain ⟨other, at_, good⟩ := cols _ (mem_of_lookup_eq_some h)
        rw [getElem?_of_mem_zipIdx m] at at_
        cases at_
        exact (CallChoice.valid_iff ..).mpr good
  · rcases p with ⟨⟨_ | _, _, _⟩, i⟩
    · change (c.orderRows.lookup i).all rows.contains = true
      cases h : c.orderRows.lookup i with
      | none => rfl
      | some r => simpa using (orders _ (mem_of_lookup_eq_some h)).2
    · change (c.orderRows.lookup i).isNone = true
      cases h : c.orderRows.lookup i with
      | none => rfl
      | some r =>
        obtain ⟨⟨_, _, at_, key⟩, _⟩ := orders _ (mem_of_lookup_eq_some h)
        rw [getElem?_of_mem_zipIdx m] at at_
        cases at_
        contradiction
  · cases h : c.havingRow with
    | none => cases query.having <;> rfl
    | some r =>
      obtain ⟨⟨_, e⟩, mem⟩ := having r (by simp [h])
      simpa [e, validHaving] using mem

/-! The independent readers permit exactly the outcomes of valid group certificates. -/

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
