module

public import Belay.Sqlite.Model.Expressions.Exec -- shake: keep
public import Belay.Sqlite.Model.Query.Eval.QueryOutputs
public import Belay.Sqlite.Model.Resolution.Exec -- shake: keep
public import Belay.Sqlite.Model.Expressions.ContextLaws
import Belay.Sqlite.Model.Query.Eval.QueryRulesLaws
import all Belay.Sqlite.Model.Expressions.StructureLaws
import all Belay.Sqlite.Model.Query.Eval.QueryOutputs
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

/-- For any {lit}`IN` or {lit}`EXISTS` read admitted by {name}`Query.stableUpdateRead`, the result rows
are equal over two source scans that agree after erasing one changed cell in every row.
This includes the same outer row in each pair. The context must give row-independent
subquery answers. The statement concerns {name}`Query.results` in scan order.
Proof sketch: reduce the plain query to a filter and projection. Induct on the scans.
The filter and the projected expression ignore the erased cell. -/
theorem Query.stableUpdateRead_unchanged {query : Query} {position : Nat} {changed : List Nat} {filter : Option Expr}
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

/-- Every expression built only from aggregate slot zero, literals, parameters
and arithmetic gives the same value in a fixed context
on any two input rows. Proof sketch: {name}`Expr.evaluate_congr` reduces the
claim to the permitted node kinds. None reads a cell or another query. -/
theorem Expr.eval_count (context : EvalContext) {value : Expr} (ok : value.any outsideCount = false)
    (left right : List Value) : value.eval context left = value.eval context right := by
  have same := Expr.evaluate_congr context context left right outsideCount (by
    intro node allowed
    cases node <;> simp [outsideCount, ReadsAgree] at allowed ⊢) value ok
  exact congrArg Prod.fst same.1

/-- Two scans with equal numbers of qualifying rows return the same result for every
query admitted by {name}`Query.stableCount`, even when the group is empty.
Proof sketch: reduce the unordered result to one group. The direct aggregate reads
the length. The scalar case sets the same count in the two evaluation contexts and
uses {name}`Expr.eval_count` to ignore the representative row. -/
theorem Query.count_of_same_length {query : Query} {position : Nat} {changed : List Nat}
    (admitted : query.stableCount position changed) (context : EvalContext)
    (left right : List (List Value))
    (same : (filtered context query left).length = (filtered context query right).length) :
    query.results context left = query.results context right := by
  simp only [stableCount, Bool.and_eq_true, beq_iff_eq] at admitted
  obtain ⟨⟨_, shape⟩, output⟩ := admitted
  have plain : query.compound = none ∧ query.distinct = none ∧ query.aggregate = true ∧
      query.orderBy = [] ∧ query.offset = 0 ∧ query.limit = none ∧ query.groupBy = [] ∧ query.having = none := by
    rw [shape]
    simp [Query.simple]
  obtain ⟨single, distinct, aggregate, order, offset, limit, groups, having⟩ := plain
  rw [query.results_unordered context single distinct order offset limit,
    query.results_unordered context single distinct order offset limit]
  generalize filtered context query left = a at same ⊢
  generalize filtered context query right = b at same ⊢
  simp [records, aggregate, queryGroups, groups, keepsGroup, having, BlockCertificate.group]
  split at output
  · rename_i cols slots
    simp [groupRecord, cols, GroupCertificate.columnCall, countRows_eval, same]
  · rename_i value cols slots
    have eq : query.groupContext context a = query.groupContext context b := by
      simp [groupContext, slots, GroupCertificate.call, countRows_eval, same]
    have ok : value.any Expr.outsideCount = false := by simpa using output
    simp [groupRecord, cols, eq]
    exact Expr.eval_count _ ok _ _
  · contradiction

/-- For every admitted count, scans that differ only at one changed position in
each row give the same result under a context with row-independent subquery answers.
The enclosing cells in each pair agree. Proof sketch: each row passes the filter
on both sides or neither, so the two groups have equal sizes. Apply
{name}`Query.count_of_same_length`. -/
theorem Query.count_unchanged {query : Query} {position : Nat} {changed : List Nat}
    (admitted : query.stableCount position changed)
    {context : EvalContext} (free : context.RowFree) {index : Nat} (member : index ∈ changed)
    (left right : List (List Value))
    (same : left.map (·.eraseIdx (query.outer + index)) = right.map (·.eraseIdx (query.outer + index))) :
    query.results context left = query.results context right := by
  apply Query.count_of_same_length admitted
  have safe : query.readsUnchanged changed := by
    simp only [stableCount, Bool.and_eq_true] at admitted
    exact admitted.1.1.1
  unfold filtered
  induction left generalizing right with
  | nil => cases right <;> first | rfl | cases same
  | cons a rest ih =>
    cases right with
    | nil => simp at same
    | cons b tail =>
      simp only [List.map_cons, List.cons.injEq] at same
      simp only [List.filter_cons, Query.filter_unchanged safe free member same.1]
      split <;> simp only [List.length_cons, ih tail same.2]

end Belay.Sqlite.Model.Resolved
