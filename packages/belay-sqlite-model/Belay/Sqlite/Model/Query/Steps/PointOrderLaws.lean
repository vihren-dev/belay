module

import all Belay.Sqlite.Model.Query.Steps.BlockCertainty
import all Belay.Sqlite.Model.Query.Calm.QueryReadiness
import Belay.Sqlite.Model.Expressions
import all Belay.Sqlite.Model.Query.Eval.PossibleSources
import all Belay.Sqlite.Model.Query.Eval.QueryEvaluation
import all Belay.Sqlite.Model.Query.Eval.QueryOperations
import all Belay.Sqlite.Model.Query.Eval.QueryOutputs
import all Belay.Sqlite.Model.Query.Steps.PointQueryLaws

public import Belay.Sqlite.Model.Query.Steps.PointQueryLaws
public import Belay.Sqlite.Model.Query.Eval.Production
import all Belay.Sqlite.Model.Query.Eval.Production

public section

set_option doc.verso true

/-! A rowid equality preserves production attempts, including a failure
after a prefix, when the retained rows agree. -/

namespace Belay.Sqlite.Model.Resolved

variable {q : Query} {ctx : EvalContext} {width : Nat} {k : Int}

/-- A point filter cannot fault on a row it rejects. Proof sketch:
both operands of the equality are fault-free, and rejection skips
the output expressions. -/
private theorem Query.PointFilter.skip (probe : q.PointFilter ctx width k)
    (row : List Value) (drop : (q.filter.all fun e => truthy (e.eval ctx row)) = false) :
    q.rowFault ctx row = .none := by
  obtain ⟨e, col, val, test | test⟩ := probe <;>
    simp only [test, Option.all_some] at drop <;>
    simp [Query.rowFault, test, Expr.evaluate_fst, Expr.fault_compare, Expr.fault_column,
      (val row).2, Fault.none_join, drop]

/-- If rejected elements pass neither fault test, removing them
preserves the first test's presence and the retained prefix before
the first occurrence of the second test, including its absence.
Proof sketch: consume the head. Only a retained element can end
the search and a discarded head contributes nothing to the prefix. -/
private theorem prefix_filter {α β : Type} (f : α → β) (keep : α → Bool)
    (may must : β → Bool)
    (skip : ∀ x, keep x = false → may (f x) = false ∧ must (f x) = false) (xs : List α) :
    (xs.map f).any may = ((xs.filter keep).map f).any may ∧
    ((xs.map f).findIdx? must).map (fun i => (xs.take i).filter keep) =
      (((xs.filter keep).map f).findIdx? must).map (fun i => (xs.filter keep).take i) := by
  induction xs with
  | nil => exact ⟨rfl, rfl⟩
  | cons x xs ih =>
    cases h : keep x with
    | false =>
      obtain ⟨noMay, noMust⟩ := skip x h
      simpa [h, List.findIdx?_cons, noMay, noMust, Option.map_map, Function.comp_def] using ih
    | true =>
      simp only [List.filter_cons, h, ↓reduceIte, List.map_cons, List.any_cons, ih.1,
        List.findIdx?_cons, true_and]
      split
      · rfl
      · simpa [Option.map_map, Function.comp_def, List.filter_cons, h] using
          congrArg (Option.map (List.cons x)) ih.2

/-- For a point filter, equal retained rows give the same possible-fault
test and the same retained prefix preceding the first mandatory row
fault. No such fault on either side is represented by two absences.
Proof sketch: normalize each side by deleting the rejected rows. -/
private theorem Query.PointFilter.prefix (probe : q.PointFilter ctx width k)
    (a b : List (List Value)) (kept : filtered ctx q a = filtered ctx q b) :
    let faults := fun xs : List (List Value) => xs.map (q.rowFault ctx)
    let before := fun xs => ((faults xs).findIdx? (· == .must)).map
      (fun i => filtered ctx q (xs.take i))
    (faults a).any (· == .may) = (faults b).any (· == .may) ∧ before a = before b := by
  intro faults before
  have reduced (xs : List (List Value)) :=
    prefix_filter (q.rowFault ctx) (fun row => q.filter.all fun e => truthy (e.eval ctx row))
      (· == .may) (· == .must) (fun x h => by rw [probe.skip x h]; exact ⟨rfl, rfl⟩) xs
  unfold filtered at kept
  have left := reduced a
  rw [kept] at left
  exact ⟨left.1.trans (reduced b).1.symm, left.2.trans (reduced b).2.symm⟩

/-- Two sources with the same fault flag and equal retained rows
give equal productions for either delivery mode, including a refusal
or a failure after a prefix. Assume a point filter, a source-bearing noncompound
query and literal window bounds. Proof sketch: ordinary runs and
distinctness agree. If reading rows can fail, compare the retained
prefix preceding the first mandatory fault before applying the limit. -/
private theorem Query.PointFilter.over (probe : q.PointFilter ctx width k)
    (a b : SourceRows) (kept : filtered ctx q a.rows = filtered ctx q b.rows)
    (fault : a.fault = b.fault)
    (source : q.sources.isEmpty = false) (plain : q.compound = none)
    (limit : q.limitParameter = none) (offset : q.offsetParameter = none) (stream : Bool) :
    q.productionOver ctx a stream = q.productionOver ctx b stream := by
  obtain ⟨runs, _⟩ := probe.results _ _ kept source plain limit offset
  obtain ⟨possible, saved⟩ := probe.prefix _ _ kept
  simp only [Query.productionOver, Query.settledRun, runs, Query.refusesDistinct,
    Query.distinctSettled, Query.distinctRecordsCertain, ↓reduceIte, plain, kept, fault,
    Query.bindWindow_literal _ _ limit offset, possible]
  cases left : (a.rows.map (q.rowFault ctx)).findIdx? (· == .must) <;>
    cases right : (b.rows.map (q.rowFault ctx)).findIdx? (· == .must) <;>
    simp only [left, right, Option.map_some, Option.map_none, Option.some.injEq] at saved
  · rfl
  · contradiction
  · contradiction
  · simp only [(probe.results _ _ saved source plain limit offset).1]

/-- On a noncompound query, equal retained rows yield identical
order listings, including the preferred group order. Proof sketch:
the grouped preference changes only the sort expressions, so the
same rows reach both the ordinary and sorter projections. -/
private theorem Query.preferred_kept (q : Query) (ctx : EvalContext)
    (a b : List (List Value)) (kept : filtered ctx q a = filtered ctx q b)
    (plain : q.compound = none) :
    q.preferredOrders ctx a = q.preferredOrders ctx b := by
  let sorted := { q with orderBy := q.groupBy.map fun (e, col) =>
    { key := .expression e, collation := col } }
  have group : sorted.results ctx a = sorted.results ctx b := by
    have rows : filtered ctx sorted a = filtered ctx sorted b := kept
    have single : sorted.compound = none := plain
    simp only [Query.results, Query.uniqueRecords, single, rows]
  have visible : q.visibleOrders ctx a = q.visibleOrders ctx b := by
    simp only [Query.visibleOrders, Query.possibleResults,
      Query.tieGroupRows, Query.results, Query.uniqueRecords, plain, kept]
  simp only [Query.preferredOrders, visible]
  rw [group]

/-- For one unconditional inner rowid source with successful lookups,
take a noncompound query with literal window bounds. A point filter
at the common payload width retaining the same zero or one stored
rows yields identical {name}`Query.productionAttempts` for both streaming modes.
This includes refusal, unmodeled orders and modeled SQL failures.
For example, a missing key agrees across two otherwise different
tables. Multiple matches give no guarantee.
Proof sketch: reduce each scan to the retained rows. A point predicate
rules out the unfiltered aggregate fallback. The rowid source uses
window production, whose readiness, fault and order tests all agree. -/
theorem Query.point_attempts (q : Query) (ctx : EvalContext) (first second : Database)
    {pos width : Nat} {k : Int} {a b : Table}
    (src : q.sources = [⟨.inner, .rowidTable pos, none⟩])
    (probe : q.PointFilter ctx width k) (plain : q.compound = none)
    (limit : q.limitParameter = none) (offset : q.offsetParameter = none)
    (left : first.table pos = some a) (right : second.table pos = some b)
    (wide : ∀ r ∈ a.rows, r.values.length = width)
    (other : ∀ r ∈ b.rows, r.values.length = width)
    (short : (a.rows.filter fun r => r.rowid == k).length ≤ 1)
    (equal : (a.rows.filter fun r => r.rowid == k) = (b.rows.filter fun r => r.rowid == k))
    (stream : Bool) :
    q.productionAttempts ctx first stream = q.productionAttempts ctx second stream := by
  have kept := probe.kept a wide short
  rw [equal, ← probe.kept b other (by rwa [← equal])] at kept
  have over := probe.over
    {rows := _, width := a.shape.columns.length + 1, fault := .none}
    {rows := _, width := b.shape.columns.length + 1, fault := .none}
    kept rfl (by simp [src]) plain limit offset stream
  have runs := (probe.results _ _ kept (by simp [src]) plain limit offset).1
  have hasFilter : q.filter.isNone = false := by
    obtain ⟨_, _, _, filter | filter⟩ := probe <;> simp [filter]
  have noAgg (s : SourceRows) : q.aggregateAttempts ctx s stream = none := by
    simp only [Query.aggregateAttempts, hasFilter, Bool.and_false]
    rfl
  simp only [Query.productionAttempts, q.source_rowid ctx first src left,
    q.source_rowid ctx second src right, src, plain,
    Query.listableOn, Query.headCertain, Query.distinctRecordsCertain, kept,
    Query.overflowOn, Query.bindWindow_literal _ _ limit offset, Query.overflowOutcome,
    noAgg, bind, Option.bind_some, Query.windowProductions, over,
    Query.settledRun, runs, Query.refusesDistinct, Query.distinctSettled, ↓reduceIte,
    Query.totallyOrdered, Query.tieGroupRows, Query.uniqueRecords, q.preferred_kept ctx _ _ kept plain]
  rfl

/-- For either delivery mode, a noncompound single inner rowid
scan with no join predicate and literal window bounds yields
equal {name}`Query.productions` when both lookups succeed and all
stored payloads have the point filter’s tested
width and the same zero or one rows match. The lists may
both be absent. Proof sketch: sequence and deduplicate the common
attempts from {name}`Query.point_attempts`. -/
theorem Query.point_productions (q : Query) (ctx : EvalContext) (first second : Database)
    {pos width : Nat} {k : Int} {a b : Table}
    (src : q.sources = [⟨.inner, .rowidTable pos, none⟩])
    (probe : q.PointFilter ctx width k) (plain : q.compound = none)
    (limit : q.limitParameter = none) (offset : q.offsetParameter = none)
    (left : first.table pos = some a) (right : second.table pos = some b)
    (wide : ∀ r ∈ a.rows, r.values.length = width)
    (other : ∀ r ∈ b.rows, r.values.length = width)
    (short : (a.rows.filter fun r => r.rowid == k).length ≤ 1)
    (equal : (a.rows.filter fun r => r.rowid == k) = (b.rows.filter fun r => r.rowid == k))
    (stream : Bool) :
    q.productions ctx first stream = q.productions ctx second stream := by
  simp only [Query.productions,
    q.point_attempts ctx first second src probe plain limit offset left right wide other short equal stream]

end Belay.Sqlite.Model.Resolved
