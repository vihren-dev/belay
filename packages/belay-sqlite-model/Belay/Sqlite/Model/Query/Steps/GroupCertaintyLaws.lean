module

import all Belay.Sqlite.Model.Query.Eval.BlockCertificate
import all Belay.Sqlite.Model.Query.Eval.GroupRow
import all Belay.Sqlite.Model.Query.Eval.QueryEval
import all Belay.Sqlite.Model.Query.Eval.QueryResults
import all Belay.Sqlite.Model.Query.Steps.AggregateChoiceLaws
import all Belay.Sqlite.Model.Query.Steps.AggregateChoicesLaws
import all Belay.Sqlite.Model.Query.Steps.BlockRelationLaws
import all Belay.Sqlite.Model.Query.Steps.CallCertain
import all Belay.Sqlite.Model.Query.Steps.GroupCertain
import all Belay.Sqlite.Model.Query.Steps.GroupCertificateLaws
import all Belay.Sqlite.Model.Query.Steps.GroupCertificateReadersLaws
import all Belay.Sqlite.Model.Query.Steps.GroupInputsLaws
import all Belay.Sqlite.Model.Query.Steps.GroupReaderLaws
public import Belay.Sqlite.Model.Query.Eval.BlockCertificate
public import Belay.Sqlite.Model.Query.Eval.GroupRow
public import Belay.Sqlite.Model.Query.Eval.QueryResults
public import Belay.Sqlite.Model.Query.Steps.BlockRelationLaws
public import Belay.Sqlite.Model.Query.Steps.GroupCertain
public import Belay.Sqlite.Model.Query.Steps.GroupInputsLaws

public section

set_option doc.verso true

/-! A group whose readers are certain permits only its default outcome. -/

namespace Belay.Sqlite.Model.Resolved

open Belay.Sqlite.Model.Bags

/-- If each item of a list permits only the indicated value, each permitted list is the
list of those values. Proof sketch: split the head choice from the tail choices. -/
theorem mapM_determined {α β : Type} {f : α → ND β} (value : α → β) {xs : List α}
    (same : ∀ x ∈ xs, ∀ b, f x b → b = value x) {vs : List β} (permits : xs.mapM f vs) :
    vs = xs.map value := by
  induction xs generalizing vs with
  | nil => exact permits
  | cons x xs ih =>
    rw [List.mapM_cons] at permits
    obtain ⟨v, h, tail, ht, rfl⟩ := permits
    rw [same _ (.head _) _ h, ih (fun a m => same a (.tail _ m)) ht, List.map_cons]

/-- If each row gives the fallback value, every permitted read gives that value.
Proof sketch: examine the valid optional row that realizes the read. -/
private theorem reader_determined {α β : Type} [BEq α] [LawfulBEq α] [BEq β] [LawfulBEq β]
    {fallback : List α → α} {empty : α} (inside : FallbackInRows fallback empty) (read : α → β)
    {rows : List α} (same : readerCertain fallback read rows = true) {v : β}
    (member : readerMeaning empty read (Bag.ofList rows) v) : v = read (fallback rows) := by
  obtain ⟨_ | r, ok, rfl⟩ := (readerMeaning_iff inside read rows v).mp member
  · rfl
  · exact beq_iff_eq.mp (List.all_eq_true.mp same r (by simpa using ok))

/-- If a group passes its certainty test, each permitted record equals its default outcome.
Proof sketch: first fix each shared call value, then each column, sort expression and HAVING
condition in that fixed context. -/
theorem Query.groupMeaning_of_certain {context : EvalContext} {query : Query} {rows : GroupRows}
    (certain : groupRecordCertain context query rows = true) {out : Option Record}
    (member : query.groupMeaning context (Bag.ofList rows) out) :
    out = query.groupOutcome context rows {} := by
  obtain ⟨calls, parts⟩ := Bool.and_eq_true_iff.mp certain
  obtain ⟨⟨columns, terms⟩, having⟩ := Bool.and_eq_true_iff.mp parts |>.imp_left
    Bool.and_eq_true_iff.mp
  obtain ⟨vs, hv, ⟨⟨cs, ts⟩, keep⟩, ⟨⟨hc, ht⟩, hk⟩, rfl⟩ := member
  have values := mapM_determined (fun a : Aggregate => a.eval context rows) (xs := query.groupCalls)
    (fun a m _ h => eq_of_callMeaning_of_certain context rows a
      (List.all_eq_true.mp calls a m) h) hv
  subst vs
  let readers := query.groupContext context rows {}
  have ctx : query.readersContext context (query.groupCallValues context rows) = readers :=
    readersContext_map ..
  change query.readersContext context (query.groupCallValues context rows) = _ at ctx
  dsimp only at hc ht hk
  unfold Query.groupCallValues at ctx
  rw [ctx] at hc ht hk
  rw [outcome_readers]
  have csEq := mapM_determined
    (fun p => readColumn context query readers rows p ({}, none)) (xs := query.columns.zipIdx)
    (fun p m v h => by
      have certain := List.all_eq_true.mp columns p m
      change columnCertain context query (query.readersContext context
        (query.groupCallValues context rows)) p rows = true at certain
      rw [show query.readersContext context (query.groupCallValues context rows) = readers from ctx]
        at certain
      rcases p with ⟨e | a, i⟩
      · exact reader_determined (columnFallback_inRows context query i) _ certain h
      · exact eq_of_callMeaning_of_certain context rows a certain h) hc
  have tsEq := mapM_determined
    (fun p : SortTerm × Nat => readTerm context query readers rows p.1 none)
    (xs := query.orderBy.zipIdx) (fun p m v h => by
      have certain := List.all_eq_true.mp terms p m
      change termCertain context query (query.readersContext context
        (query.groupCallValues context rows)) p rows = true at certain
      rw [show query.readersContext context (query.groupCallValues context rows) = readers from ctx]
        at certain
      rcases p with ⟨⟨e | _, _, _⟩, i⟩
      · exact reader_determined (groupRow_inRows context query) _ certain h
      · exact h) ht
  have keepEq : keep = readHaving context query readers rows none := by
    change havingCertain context query (query.readersContext context
      (query.groupCallValues context rows)) query.having rows = true at having
    rw [show query.readersContext context (query.groupCallValues context rows) = readers from ctx]
      at having
    unfold readHaving
    cases h : query.having with
    | none => simpa [h, havingMeaning] using hk
    | some e =>
      rw [h] at hk having
      exact reader_determined (groupRow_inRows context query) _ having hk
  rw [csEq, tsEq, keepEq]
  rfl

end Belay.Sqlite.Model.Resolved
