module

import all Belay.Sqlite.Model.Query.Eval.BlockCertificate
import all Belay.Sqlite.Model.Query.Eval.BlockCertificateValidityLaws
import all Belay.Sqlite.Model.Query.Eval.GroupRow
import all Belay.Sqlite.Model.Query.Eval.QueryEval
import all Belay.Sqlite.Model.Query.Eval.QueryResults
import all Belay.Sqlite.Model.Query.Steps.BlockCertificateValid
import all Belay.Sqlite.Model.Query.Steps.GroupCertain
import all Belay.Sqlite.Model.Query.Steps.GroupInputsLaws
import all Belay.Sqlite.Model.Query.Steps.GroupReaderLaws
import all Belay.Sqlite.Model.Query.Steps.KeyedEntriesLaws
import all Belay.Sqlite.Model.Query.Steps.ReaderChoicesLaws
public import Belay.Sqlite.Model.Query.Eval.BlockCertificate
public import Belay.Sqlite.Model.Query.Eval.BlockCertificateValidityLaws
public import Belay.Sqlite.Model.Query.Eval.GroupRow
public import Belay.Sqlite.Model.Query.Eval.QueryResults
public import Belay.Sqlite.Model.Query.Steps.BlockCertificateValid
public import Belay.Sqlite.Model.Query.Steps.GroupCertain
public import Belay.Sqlite.Model.Query.Steps.GroupInputsLaws
public import Belay.Sqlite.Model.Query.Steps.GroupReaderLaws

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

end Belay.Sqlite.Model.Resolved
