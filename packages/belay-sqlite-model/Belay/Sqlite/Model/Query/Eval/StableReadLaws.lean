module

public import Belay.Sqlite.Model.Expressions.Exec -- shake: keep
public import Belay.Sqlite.Model.Query.Eval.QueryOutputs
public import Belay.Sqlite.Model.Resolution.Exec -- shake: keep
public import Belay.Sqlite.Model.Expressions.ContextLaws
import Belay.Sqlite.Model.Query.Eval.SelectSubqueryRulesLaws
import all Belay.Sqlite.Model.Query.Eval.QueryEvaluation
import all Belay.Sqlite.Model.Query.Eval.SelectRulesLaws
import all Belay.Sqlite.Model.Resolution.Select.QueryBody
import all Belay.Sqlite.Model.Resolution.Write.StableSelfReads

public section

set_option doc.verso true

namespace Belay.Sqlite.Model.Resolved

/-- For every query that passes {name}`Query.readsUnchanged`, every expression in it
gives the same value over two rows that agree after removal of one changed cell.
The context must give row-independent subquery answers. Proof sketch: evaluate the same
expression with the unused column removed on each side by {name}`Expr.eval_dropColumn`. -/
theorem Query.eval_unchanged {query : Query} {changed : List Nat} (safe : query.readsUnchanged changed)
    {context : EvalContext} (free : context.RowFree) {index : Nat} (member : index ∈ changed)
    {left right : List Value} (same : left.eraseIdx (query.outer + index) = right.eraseIdx (query.outer + index))
    {value : Expr} (used : value ∈ query.expressions) :
    value.eval context left = value.eval context right := by
  simp only [readsUnchanged, List.all_eq_true, Bool.not_eq_true'] at safe
  have unused := safe value used index member
  rw [← Expr.eval_dropColumn context free _ left unused, ← Expr.eval_dropColumn context free _ right unused, same]

/-- Under the hypotheses of {name}`Query.eval_unchanged`, the filter keeps either both
rows or neither. Proof sketch: the optional condition belongs to {name}`Query.expressions`. -/
theorem Query.filter_unchanged {query : Query} {changed : List Nat} (safe : query.readsUnchanged changed)
    {context : EvalContext} (free : context.RowFree) {index : Nat} (member : index ∈ changed)
    {left right : List Value} (same : left.eraseIdx (query.outer + index) = right.eraseIdx (query.outer + index)) :
    query.filter.all (fun e => truthy (e.eval context left)) =
      query.filter.all (fun e => truthy (e.eval context right)) := by
  cases h : query.filter with
  | none => rfl
  | some e =>
    have used : e ∈ query.expressions := by simp [Query.expressions, h]
    simp [Query.eval_unchanged safe free member same used]

/-- For a membership read admitted by {name}`Query.stableUpdateRead`, the result rows
are equal over two source scans that agree after erasing one changed cell in every row.
This includes the same outer row in each pair. The context must give row-independent
subquery answers. The statement concerns {name}`Query.results` in scan order.
Proof sketch: reduce the plain query to a filter and projection. Induct on the scans.
The filter and the projected expression ignore the erased cell. -/
theorem Query.membership_unchanged {query : Query} {position : Nat} {changed : List Nat} {filter : Option Expr}
    (admitted : query.stableUpdateRead position changed filter)
    {context : EvalContext} (free : context.RowFree) {index : Nat} (member : index ∈ changed)
    (left right : List (List Value))
    (same : left.map (·.eraseIdx (query.outer + index)) = right.map (·.eraseIdx (query.outer + index))) :
    query.results context left = query.results context right := by
  simp only [stableUpdateRead, Bool.and_eq_true, beq_iff_eq] at admitted
  obtain ⟨⟨⟨⟨safe, _⟩, _⟩, columns⟩, shape⟩ := admitted
  have plain : query.compound = none ∧ query.distinct = none ∧ query.aggregate = false ∧
      query.orderBy = [] ∧ query.offset = 0 ∧ query.limit = none := by
    rw [shape]
    simp [Query.simple]
  obtain ⟨single, distinct, aggregate, order, offset, limit⟩ := plain
  rw [Query.results_plain_unordered context single distinct aggregate order offset limit,
    Query.results_plain_unordered context single distinct aggregate order offset limit]
  have projected : ∃ e, query.columns = [.scalar e] := by
    split at columns
    · exact ⟨_, by assumption⟩
    · contradiction
  obtain ⟨e, he⟩ := projected
  have used : e ∈ query.expressions := by simp [Query.expressions, Query.keptExpressions, he, Output.scalars]
  unfold filtered
  induction left generalizing right with
  | nil => cases right <;> first | rfl | cases same
  | cons a rest ih =>
    cases right with
    | nil => simp at same
    | cons b tail =>
      simp only [List.map_cons, List.cons.injEq] at same
      have out : query.rowOutput context a = query.rowOutput context b := by
        simp [Query.rowOutput, he, Query.eval_unchanged safe free member same.1 used]
      simp only [List.filter_cons, Query.filter_unchanged safe free member same.1]
      split <;> simp only [List.map_cons, ih tail same.2, out]

end Belay.Sqlite.Model.Resolved
