module

public import Belay.Sqlite.Model.Query.Eval.NestedDispatch
public import Belay.Sqlite.Model.Query.Steps.PermittedRun
import Belay.Sqlite.Model.Query.Steps.ListingAgreementLaws
import Belay.Sqlite.Model.Query.Steps.ExpressionTableDepthLaws
import Belay.Sqlite.Model.Query.Steps.SourceOccurrenceAgreementLaws
import all Belay.Sqlite.Model.Query.Eval.NestedDispatch
import all Belay.Sqlite.Model.Query.Eval.NestedQuery
import all Belay.Sqlite.Model.Query.Steps.PermittedRun
import all Belay.Sqlite.Model.Query.Steps.BlockCertainty
import all Belay.Sqlite.Model.Query.Calm.QueryReadiness
public import Belay.Sqlite.Model.Query.Eval.PossibleSources
public import Belay.Sqlite.Model.Query.Eval.QueryRulesLaws
import Belay.Sqlite.Model.Expressions
import all Belay.Sqlite.Model.Query.Eval.PossibleSources
import all Belay.Sqlite.Model.Query.Eval.QueryEvaluation
import all Belay.Sqlite.Model.Query.Eval.QueryOperations
import all Belay.Sqlite.Model.Query.Eval.QueryOutputs

import Belay.Sqlite.Model.Bags
import Belay.Sqlite.Model.Query.Calm.ReadinessPermutationLaws
import Belay.Sqlite.Model.Query.Eval.PossibleResultsLaws
import Belay.Sqlite.Model.Query.Eval.SourceLaws
import Belay.Sqlite.Model.Query.Eval.ScanLaws

public section

set_option doc.verso true

/-! Full reads depend on the input bag even when their sample order varies. -/

namespace Belay.Sqlite.Model.Resolved
open Bags

/-- A single query with no compound part, DISTINCT, grouping keys or
HAVING. Its literal offset is zero and it has no literal limit, offset
parameter or limit parameter. Either the aggregate flag is false or
the only output is {lit}`COUNT(*)`, with no sort keys and an aggregate
list that is empty or contains only that count once. -/
structure Query.Whole (q : Query) : Prop where
  /-- One block. -/
  plain : q.compound = none
  /-- No choice of a distinct representative. -/
  duplicates : q.distinct = none
  /-- The full ranking starts at the first row. -/
  offset : q.offset = 0
  /-- Keep every row. -/
  limit : q.limit = none
  /-- No parameter changes the starting point. -/
  start : q.offsetParameter = none
  /-- No parameter changes the size. -/
  size : q.limitParameter = none
  /-- No grouping keys. -/
  groups : q.groupBy = []
  /-- No aggregate filter. -/
  having : q.having = none
  /-- Either the aggregate flag is false or the sole output is {lit}`COUNT(*)`
  with no sort keys and an empty aggregate list or one count entry. -/
  kind : q.aggregate = false ∨ (q.columns = [.aggregate .countRows] ∧ q.orderBy = [] ∧
    (q.aggregates = [] ∨ q.aggregates = [.countRows]))

variable {q : Query} {ctx : EvalContext} {xs ys : List (List Value)}

/-- For all whole reads and contexts, permuting inputs permutes the
result rows with their sort keys. Proof sketch: filtering preserves
permutations. The sole count group depends only on the filtered length. -/
theorem Query.Whole.records_perm (h : q.Whole) (p : xs.Perm ys) (ctx : EvalContext) :
    (q.uniqueRecords ctx xs).Perm (q.uniqueRecords ctx ys) := by
  have kept : (filtered ctx q xs).Perm (filtered ctx q ys) := p.filter _
  simp only [uniqueRecords, h.plain, h.duplicates, records]
  cases agg : q.aggregate
  · exact kept.map _
  · obtain ⟨cols, order, _⟩ := h.kind.resolve_left (by simp [agg])
    simp [queryGroups, h.groups, keepsGroup, h.having, groupRecord, cols, order,
      GroupCertificate.columnCall, countRows_eval, kept.length_eq]

/-- Every permutation gives the same complete list of ranked results
for a whole read. This allows ties and different sample rows within each
tie group. Proof sketch: stable sorting gives equal bags in corresponding
tie groups. Project those bags and take the complete window. -/
theorem Query.Whole.possible (h : q.Whole) (p : xs.Perm ys) (ctx : EvalContext) :
    q.possibleResults ctx xs = q.possibleResults ctx ys := by
  have eq := Ranked.rankLists_perm q.recordOrder q.recordOrder_total q.recordOrder_trans
    (h.records_perm p ctx)
  have project := congrArg (List.map (Bag.map Prod.fst)) eq
  simp only [possibleResults, h.offset, h.limit, tieGroupRows]
  apply congrArg (List.map _)
  apply Ranked.whole_window
  simpa only [List.map_map, Function.comp_def, Bag.map_ofList] using project

/-- Every eligible whole read has a complete ranking for each input.
Proof sketch: projections have no aggregate choices, and counting is
independent of the representative and the group order. -/
theorem Query.Whole.listed (h : q.Whole) (ctx : EvalContext) (rows : List (List Value)) :
    q.listableOn ctx rows = true := by
  rcases h.kind with proj | ⟨cols, order, slots | slots⟩
  · simp [listableOn, headCertain, recordsCertain, recordsCertainOf, proj,
      distinctRecordsCertain, h.duplicates]
  all_goals
    cases agg : q.aggregate <;>
      simp [listableOn, headCertain, recordsCertain, recordsCertainOf, agg,
        distinctRecordsCertain, h.duplicates, groupRecordCertain, groupCalls, slots,
        groupBlockCertain, cols, order, columnCertain, callCertain, havingCertain, h.having]

/-- The termination flags for the default evaluator, excluding the rows
that can be sampled in different orders within a tie. -/
@[expose] def QueryRun.flags (run : QueryRun) := (run.mismatch, run.overflow, run.fault)

/-- A whole read on permuted inputs has the same failure flags.
Proof sketch: fault checks use membership. Neither a projection nor
a count can overflow its aggregate. -/
theorem Query.Whole.flags (h : q.Whole) (p : xs.Perm ys) (ctx : EvalContext) :
    (q.run ctx xs).flags = (q.run ctx ys).flags := by
  have kept : (filtered ctx q xs).Perm (filtered ctx q ys) := p.filter _
  have may : q.mayFail ctx xs = q.mayFail ctx ys := by
    simp only [mayFail, anyMayFail, (p.cons []).any_eq, (kept.append_right _).any_eq]
  have noOverflow : ∀ rows, q.fails ctx rows = false := by
    intro rows
    rcases h.kind with proj | ⟨cols, _, slots | slots⟩
    · simp [fails, proj]
    all_goals simp [fails, slots, cols, Aggregate.fails]
  simp only [QueryRun.flags, Query.run, h.plain, bindWindow_literal _ _ h.size h.start,
    mustFail, p.any_eq, may, noOverflow]
  rfl

/-- For any eligible whole read with one unconditional inner table and
no subqueries, if both table lookups succeed and their payloads agree
as bags, every clock, counter state and binding list gives the same
termination flags, readiness, ranked results and permitted sample option.
The physical rowids, sample order and table widths can differ. This gives
no conclusion about reads of the hidden rowid.
Proof sketch: both scans permute the same payloads. Apply the whole
read laws for flags, ranking and listing. The overflow check and
readiness are invariant under permutation. -/
theorem Query.Whole.observations (h : q.Whole) (clock : Int) (counts : Counters)
    (params : List Value) (first second : Database) {pos : Nat} {a b : Table}
    (src : q.sources = [QuerySource.first pos])
    (left : first.table pos = some a) (right : second.table pos = some b)
    (perm : (a.rows.map Row.values).Perm (b.rows.map Row.values)) :
    (q.runOn clock counts params first []).map (fun r => r.2.flags) =
      (q.runOn clock counts params second []).map (fun r => r.2.flags) ∧
    q.described clock counts params first [] = q.described clock counts params second [] ∧
    q.possibleOn clock counts params first [] = q.possibleOn clock counts params second [] ∧
    q.permittedOn clock counts params first [] = q.permittedOn clock counts params second [] := by
  let ctx := statementContext clock counts params first [] none
  have ctxEq := statementContext_agrees clock counts params second first [] none none (by simp)
  have noNested := statementContext_aggregates clock counts params first [] none
  have p := (sourceRows_perm a).trans (perm.trans (sourceRows_perm b).symm)
  have ready := q.readinessOn_perm ctx (a := ⟨sourceRows a, a.shape.columns.length, .none, []⟩)
    (b := ⟨sourceRows b, b.shape.columns.length, .none, []⟩) h.plain p rfl
  unfold readinessOn at ready
  have bound := bindWindow_literal ctx.parameters q h.size h.start
  have possible := h.possible p ctx
  have flags := h.flags p ctx
  unfold ctx at bound ready possible flags
  simp only [described, possibleOn, permittedOn, runOn, ctxEq,
    nestedAnswer_nil _ _ _ _ _ noNested, source_first _ q first _ a src left,
    source_first _ q second _ b src right, Option.map_some, Option.bind_some, Option.all_some,
    bindWindow_literal params q h.size h.start, possible, flags, readyWith, ready, listable,
    h.listed, refusesDistinct, distinctSettled, distinctRecordsCertain, h.duplicates,
    h.plain, bound, Bool.not_true, Bool.and_false]
  simp

end Belay.Sqlite.Model.Resolved
