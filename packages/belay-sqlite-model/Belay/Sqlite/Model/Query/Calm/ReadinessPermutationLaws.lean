module

import Belay.Sqlite.Model.Expressions.EvaluationLaws
import all Belay.Sqlite.Model.Query.Calm.ExecutionError
import all Belay.Sqlite.Model.Query.Calm.NestedReadiness
import all Belay.Sqlite.Model.Query.Calm.OverflowOutcomeLaws
import all Belay.Sqlite.Model.Query.Calm.QueryReadiness
import all Belay.Sqlite.Model.Query.Calm.QueryReadinessLaws
import all Belay.Sqlite.Model.Query.Calm.ReadinessLaws
import all Belay.Sqlite.Model.Query.Calm.SumCertain
import all Belay.Sqlite.Model.Query.Eval.BlockCertificate
import all Belay.Sqlite.Model.Query.Eval.GroupsPairwiseLaws
import all Belay.Sqlite.Model.Query.Eval.NestedRun
import all Belay.Sqlite.Model.Query.Eval.QueryEval
import all Belay.Sqlite.Model.Query.Eval.QueryFunctions
import all Belay.Sqlite.Model.Query.Eval.QueryResults
import all Belay.Sqlite.Model.Query.Eval.QueryRun
import all Belay.Sqlite.Model.Query.Eval.QueryWindow
import all Belay.Sqlite.Model.Query.Eval.RunningSumRangeLaws
import all Belay.Sqlite.Model.Query.Steps.GroupPartitionLaws
import all Belay.Sqlite.Model.Query.Steps.NestedDemandLaws
public import Belay.Sqlite.Model.Query.Calm.ExecutionError
public import Belay.Sqlite.Model.Query.Calm.NestedReadiness
public import Belay.Sqlite.Model.Query.Calm.OverflowOutcomeLaws
public import Belay.Sqlite.Model.Query.Calm.QueryReadiness
public import Belay.Sqlite.Model.Query.Calm.SumCertain
public import Belay.Sqlite.Model.Query.Eval.BlockCertificate
public import Belay.Sqlite.Model.Query.Eval.NestedRun
public import Belay.Sqlite.Model.Query.Eval.QueryEval
public import Belay.Sqlite.Model.Query.Eval.QueryFunctions
public import Belay.Sqlite.Model.Query.Eval.QueryRun
public import Belay.Sqlite.Model.Query.Eval.RunningSumRangeLaws

public section

set_option doc.verso true

/-! Permuting the input rows preserves query readiness and overflow decisions. -/

namespace Belay.Sqlite.Model
open Bags

/-- Every permutation of the input values gives the same {name}`sumOrderTest`.
The class tests and the three integer sums depend only on the bag. -/
theorem sumOrderTest_perm {xs ys : List Value} (p : xs.Perm ys) :
    sumOrderTest xs = sumOrderTest ys := by
  have w := p.map Value.sumWeight
  simp only [sumOrderTest, p.all_eq, rangeExit, int_sum_perm w, (parts_perm w).1, (parts_perm w).2]

namespace Resolved

/-- Permuting a group preserves {name}`Aggregate.overflowExit` for every call and context. -/
private theorem Aggregate.overflowExit_perm (a : Aggregate) (ctx : EvalContext)
    {xs ys : List (List Value)} (p : xs.Perm ys) :
    a.overflowExit ctx xs = a.overflowExit ctx ys := by
  cases a <;> first | rfl | exact sumOrderTest_perm (p.map _)

/-- Permuting a group preserves {name}`Query.overflowExits` for every query and context. -/
private theorem Query.overflowExits_perm (q : Query) (ctx : EvalContext)
    {xs ys : List (List Value)} (p : xs.Perm ys) :
    q.overflowExits ctx xs = q.overflowExits ctx ys := by
  unfold overflowExits
  congr 1
  · exact List.map_congr_left fun a _ => a.overflowExit_perm ctx p
  · apply congrArg (fun f => q.columns.filterMap f)
    funext col
    cases col <;> simp [Aggregate.overflowExit_perm _ ctx p]

/-- For every block and context, permuting source rows preserves {name}`Query.overflowOutcome`.
Filtering preserves a permutation. Grouping gives the same bag of group bags.
Each group contributes the same overflow cases in each arrangement. -/
theorem Query.overflowOutcome_perm (q : Query) (ctx : EvalContext)
    {xs ys : List (List Value)} (p : xs.Perm ys) :
    q.overflowOutcome ctx xs = q.overflowOutcome ctx ys := by
  have kept : (filtered ctx q xs).Perm (filtered ctx q ys) := p.filter _
  let exits : Bag (List Value) → List (Option RangeExit) :=
    Quotient.lift (q.overflowExits ctx) fun _ _ h => q.overflowExits_perm ctx h
  have grouped : ((queryGroups ctx q (filtered ctx q xs)).map Bag.ofList).Perm
      ((queryGroups ctx q (filtered ctx q ys)).map Bag.ofList) := by
    unfold queryGroups
    split
    · simp [Bag.ofList_eq_iff.mpr kept]
    · rw [← Bag.ofList_eq_iff, ← groupBy_ofList_groups, ← groupBy_ofList_groups,
        Bag.ofList_eq_iff.mpr kept]
  have cases_ := grouped.flatMap_right exits
  simp only [List.flatMap_map] at cases_
  change ((queryGroups ctx q (filtered ctx q xs)).flatMap (q.overflowExits ctx)).Perm
    ((queryGroups ctx q (filtered ctx q ys)).flatMap (q.overflowExits ctx)) at cases_
  simp only [overflowOutcome, List.contains_iff_mem, cases_.mem_iff, cases_.all_eq]

/-- For any noncompound block, permuting its source rows preserves {name}`Query.readinessOn`
when the source faults agree. The window binds independently of the rows. The fault tests
inspect row membership and the overflow test depends only on the bag of rows. -/
theorem Query.readinessOn_perm (q : Query) (ctx : EvalContext) {a b : SourceRows}
    (block : q.compound = none) (p : a.rows.Perm b.rows) (fault : a.fault = b.fault) :
    q.readinessOn ctx a = q.readinessOn ctx b := by
  unfold readinessOn readinessWith overflowOn run
  rw [block, fault]
  cases h : q.bindWindow ctx.parameters with
  | none => rfl
  | some bound =>
    have kept : (filtered ctx bound a.rows).Perm (filtered ctx bound b.rows) := p.filter _
    have may : bound.mayFail ctx a.rows = bound.mayFail ctx b.rows := by
      simp only [mayFail, anyMayFail, (p.cons []).any_eq, (kept.append_right _).any_eq]
    simp only [mustFail, p.any_eq, may, bound.overflowOutcome_perm ctx p] <;> rfl

/-- On any source, a definite {name}`Query.checkedBlockEnding` is the ending of every
certificate that arranges its groups. An uncertain check imposes no condition.
The success and error laws fix the flags used by {name}`QueryRun.blockEnding`. -/
theorem Query.blockEnding_of_checked {q : Query} {ctx : EvalContext} {src : SourceRows}
    {c : BlockCertificate} (valid : c.ArrangesGroups)
    (known : q.checkedBlockEnding ctx src ≠ .may) :
    (q.run ctx src.rows c).blockEnding q src = q.checkedBlockEnding ctx src := by
  unfold checkedBlockEnding at known ⊢
  cases h : q.readinessOn ctx src with
  | refused => simp [h] at known
  | noneFails =>
    obtain ⟨quiet, fault, overflow, mismatch⟩ := Query.readinessOn_noneFails h valid
    simp [QueryRun.blockEnding, quiet, fault, overflow, mismatch, Fault.none_join]
  | fails err =>
    have error := Query.readinessOn_fails h valid
    have quiet := q.readinessWith_ne_refused (by
      change q.readinessOn ctx src ≠ .refused
      simp [h])
    have same := (q.run_fault_mismatch ctx src.rows c).1
    unfold QueryRun.error at error
    split at error <;> (try split at error) <;> (try split at error) <;>
      cases error <;> simp_all [QueryRun.blockEnding, Fault.none_join]

end Resolved
end Belay.Sqlite.Model
