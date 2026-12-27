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

public section

set_option doc.verso true

/-! A rowid equality fixes the rows retained by the ordinary SELECT evaluator. -/

namespace Belay.Sqlite.Model.Resolved

/-- In a given context the expression evaluates to the given integer
without a fault on every row, including the empty row. For example, a
literal integer meets this condition without parameters. -/
def Expr.PointValue (e : Expr) (ctx : EvalContext) (k : Int) : Prop :=
  ∀ row, e.eval ctx row = .integer k ∧ (e.evaluate ctx row).2 = .none

/-- An integer literal gives its own key in any context.
Proof sketch: literal evaluation ignores the row. -/
theorem Expr.literal_point (ctx : EvalContext) (k : Int) :
    (Expr.literal (.integer k)).PointValue ctx k := by
  intro row
  exact ⟨Expr.eval_literal .., Expr.fault_literal ..⟩

/-- If a parameter resolves to the given integer, it supplies that key
on every row. An unbound parameter gives no claim.
Proof sketch: use the parameter evaluation and fault laws. -/
theorem Expr.parameter_point {ctx : EvalContext} {n : Nat} {k : Int}
    (hit : parameterValue ctx.parameters n = .integer k) :
    (Expr.parameter n).PointValue ctx k := by
  intro row
  exact ⟨(Expr.eval_parameter ..).trans hit, Expr.fault_parameter ..⟩

/-- A point filter is equality under integer affinity between the
given column and a fault-free constant key, in either order and any
collation. For example, use the number of visible columns to address
the appended rowid. An absent filter does not qualify. -/
@[expose] def Query.PointFilter (q : Query) (ctx : EvalContext) (width : Nat) (k : Int) : Prop :=
  ∃ e col, e.PointValue ctx k ∧
    (q.filter = some (.compare .eq (some .integer) (.column width) e col) ∨
     q.filter = some (.compare .eq (some .integer) e (.column width) col))

/-- Integer affinity and any collation preserve equality of integer operands. -/
private theorem test_int {ctx : EvalContext} {row : List Value} {x y : Expr}
    {a b : Int} (hx : x.eval ctx row = .integer a) (hy : y.eval ctx row = .integer b)
    (col : Collation) :
    truthy ((Expr.compare .eq (some .integer) x y col).eval ctx row) = (a == b) := by
  rw [Expr.eval_compare, hx, hy, comparisonOperands_integer_fst (by decide),
    comparisonOperands_integer_snd (by decide), Bool.eq_iff_iff, truthy_eq_apply]
  simp [Collation.compare_integer]

/-- For every query, context, column width, integer key and row,
if {name}`Query.PointFilter` holds and the payload has this width,
the truth test on {lit}`r.values ++ [.integer r.rowid]` equals
{lit}`r.rowid == k`. Other filters or widths give no guarantee.
Proof sketch: evaluate the column at the end of the payload and
compare the two integer values in the recorded operand order. -/
theorem Query.PointFilter.test {q : Query} {ctx : EvalContext} {width : Nat} {k : Int}
    (probe : q.PointFilter ctx width k) (r : Row) (wide : r.values.length = width) :
    (q.filter.all fun e => truthy (e.eval ctx (r.values ++ [.integer r.rowid]))) = (r.rowid == k) := by
  have cell : (Expr.column width).eval ctx (r.values ++ [.integer r.rowid]) = .integer r.rowid := by
    rw [Expr.eval_column, List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_of_eq wide)]
    simp [wide]
  obtain ⟨e, col, val, test | test⟩ := probe
  · rw [test]
    exact test_int cell (val _).1 col
  · rw [test, BEq.comm]
    exact test_int (val _).1 cell col

/-- For every query, context, width, integer key and list of rows,
{name}`Query.PointFilter` implies {name}`anyMayFail` on those rows and
the filter list is false. No guarantee applies to other filters.
Proof sketch: the column and the constant key are both fault-free
on every row, in either operand order. -/
theorem Query.PointFilter.safe {q : Query} {ctx : EvalContext} {width : Nat} {k : Int}
    (probe : q.PointFilter ctx width k) (rows : List (List Value)) :
    anyMayFail ctx rows q.filter.toList = false := by
  obtain ⟨e, col, val, test | test⟩ := probe <;>
    simp [test, anyMayFail, List.any_eq_false, Expr.mayFailOn_eq, Expr.fault_compare,
      Expr.fault_column, fun row => (val row).2, Fault.none_join]

/-- For any query, context, database, position and table, assume a
single unconditional inner rowid source and successful table lookup
at that position. With no initial image, {name}`Query.source` returns
a width one greater than the column count, no fault, and appends the
physical key to each scan row. Other sources or failed lookups give
no guarantee. Proof sketch: the left input is one
empty row and every right row matches it. -/
theorem Query.source_rowid (q : Query) (ctx : EvalContext) (db : Database)
    {pos : Nat} {t : Table} (src : q.sources = [⟨.inner, .rowidTable pos, none⟩])
    (hit : db.table pos = some t) :
    q.source ctx db none = some {
      rows := t.scanRows.map fun r => r.values ++ [.integer r.rowid]
      width := t.shape.columns.length + 1
      fault := .none } := by
  simp [Query.source, src, QuerySource.join, hit, joinRows, joinRow, joinMatches,
    QuerySource.matches]

/-- A permutation of at most one element is identical to the input. -/
private theorem short_perm {xs ys : List Row} (perm : xs.Perm ys) (short : ys.length ≤ 1) :
    xs = ys := by
  cases ys with
  | nil => exact List.perm_nil.mp perm
  | cons y ys =>
    cases ys with
    | nil => exact List.perm_singleton.mp perm
    | cons => simp at short

/-- For every point filter and table with payloads of its declared
width, if at most one stored row has the requested key, filtering the
rowid scan gives exactly those stored matches with the rowid appended.
An absent key gives no rows. Multiple matches fall outside the claim.
Proof sketch: commute filtering with appending the rowid. The scan is
a permutation, and at most one surviving row fixes the result order. -/
theorem Query.PointFilter.kept {q : Query} {ctx : EvalContext} {width : Nat} {k : Int}
    (probe : q.PointFilter ctx width k) (t : Table)
    (wide : ∀ r ∈ t.rows, r.values.length = width)
    (short : (t.rows.filter fun r => r.rowid == k).length ≤ 1) :
    filtered ctx q (t.scanRows.map fun r => r.values ++ [.integer r.rowid]) =
      (t.rows.filter fun r => r.rowid == k).map fun r => r.values ++ [.integer r.rowid] := by
  rw [filtered, List.filter_map]
  apply congrArg (List.map _)
  have reduce := short_perm (t.scanRows_perm.filter (fun r => r.rowid == k)) short
  rw [← reduce]
  exact List.filter_congr fun r mem => probe.test r (wide r (t.scanRows_perm.mem_iff.mp mem))

/-- For any noncompound query with a source and literal window bounds,
if a point filter retains the same rows on two source lists, the ordinary
run agrees for every certificate, and the possible ranked results agree.
The rows discarded by the filter can differ. The claim excludes missing
sources, compound queries and window parameters.
Proof sketch: only the fault checks inspect rows before filtering. The
filter is safe, and the presence of a source disables the mandatory
fault check. The remaining operations use the equal retained lists. -/
theorem Query.PointFilter.results {q : Query} {ctx : EvalContext} {width : Nat} {k : Int}
    (probe : q.PointFilter ctx width k) (a b : List (List Value))
    (rows : filtered ctx q a = filtered ctx q b)
    (source : q.sources.isEmpty = false) (plain : q.compound = none)
    (limit : q.limitParameter = none) (offset : q.offsetParameter = none) :
    (∀ cert, q.run ctx a cert = q.run ctx b cert) ∧
      q.possibleResults ctx a = q.possibleResults ctx b := by
  constructor
  · intro cert
    simp only [Query.run, plain, Query.bindWindow_literal _ _ limit offset,
      Query.results, Query.uniqueRecords, Query.mustFail, source, Bool.false_and,
      Query.mayFail, probe.safe, Query.fails, rows]
  · simp only [Query.possibleResults, Query.tieGroupRows, Query.uniqueRecords, plain, rows]

/-- For two successful table lookups at the same position, take an
ordinary SELECT with a single unconditional inner rowid source, no
compound and literal window bounds. Suppose its point filter uses the
payload width of every stored row and both tables have the same list
of at most one matching row. Then the ordinary query runs agree for all
certificates and the possible ranked results agree. For example, an
absent key gives the same answer for a count over either table.
This compares result projections of {name}`Query.source` scans with no
initial image. Multiple matches or other failed premises give no guarantee.
Proof sketch: unfold the two ordinary scans, use the physical key to
identify the retained rows, then apply {name}`Query.PointFilter.results`. -/
theorem Query.point_scan (q : Query) (ctx : EvalContext) (first second : Database)
    {pos width : Nat} {k : Int} {a b : Table}
    (src : q.sources = [⟨.inner, .rowidTable pos, none⟩])
    (probe : q.PointFilter ctx width k) (plain : q.compound = none)
    (limit : q.limitParameter = none) (offset : q.offsetParameter = none)
    (left : first.table pos = some a) (right : second.table pos = some b)
    (wide : ∀ r ∈ a.rows, r.values.length = width)
    (other : ∀ r ∈ b.rows, r.values.length = width)
    (short : (a.rows.filter fun r => r.rowid == k).length ≤ 1)
    (equal : (a.rows.filter fun r => r.rowid == k) = (b.rows.filter fun r => r.rowid == k)) :
    let view := fun s : SourceRows => ((fun cert => q.run ctx s.rows cert), q.possibleResults ctx s.rows)
    (q.source ctx first none).map view = (q.source ctx second none).map view := by
  have kept := probe.kept a wide short
  rw [equal, ← probe.kept b other (by rwa [← equal])] at kept
  obtain ⟨runs, possible⟩ := probe.results _ _ kept (by simp [src]) plain limit offset
  rw [q.source_rowid ctx first src left, q.source_rowid ctx second src right]
  exact congrArg some (Prod.ext (funext runs) possible)

/-- For every point query on one unconditional inner rowid source with
no subqueries, no compound and literal window bounds, assume both tables
exist, every payload has the tested width, and the same zero or one
stored rows match the key. At the same clock, counters and parameters,
the run projection, readiness decision, possible ranked results and
permitted ranking all agree. For example, changing other keys leaves
a count at a missing key unchanged. Multiple matches give no guarantee.
Proof sketch: the evaluator uses a common context and ordinary block
dispatch. Equal retained rows fix the run, overflow, distinctness and
ranking checks, even though the full scan rows may differ. -/
theorem Query.point_observations (q : Query) (clock : Int) (counts : Counters)
    (params : List Value) (first second : Database)
    {pos width : Nat} {k : Int} {a b : Table}
    (src : q.sources = [⟨.inner, .rowidTable pos, none⟩])
    (probe : q.PointFilter (statementContext clock counts params first [] none) width k)
    (plain : q.compound = none) (limit : q.limitParameter = none) (offset : q.offsetParameter = none)
    (left : first.table pos = some a) (right : second.table pos = some b)
    (wide : ∀ r ∈ a.rows, r.values.length = width)
    (other : ∀ r ∈ b.rows, r.values.length = width)
    (short : (a.rows.filter fun r => r.rowid == k).length ≤ 1)
    (equal : (a.rows.filter fun r => r.rowid == k) = (b.rows.filter fun r => r.rowid == k)) :
    (q.runOn clock counts params first []).map Prod.snd =
      (q.runOn clock counts params second []).map Prod.snd ∧
    q.described clock counts params first [] = q.described clock counts params second [] ∧
    q.possibleOn clock counts params first [] = q.possibleOn clock counts params second [] ∧
    q.permittedOn clock counts params first [] = q.permittedOn clock counts params second [] := by
  let ctx := statementContext clock counts params first [] none
  have ctxEq := statementContext_agrees clock counts params second first [] none none (by simp)
  have noNested := statementContext_aggregates clock counts params first [] none
  have kept := probe.kept a wide short
  rw [equal, ← probe.kept b other (by rwa [← equal])] at kept
  obtain ⟨runs, possible⟩ := probe.results _ _ kept (by simp [src]) plain limit offset
  have window := Query.bindWindow_literal params q limit offset
  have bound := Query.bindWindow_literal ctx.parameters q limit offset
  unfold ctx at bound
  simp only [Query.described, Query.possibleOn, Query.permittedOn, Query.runOn, ctxEq,
    Query.nestedAnswer_nil _ _ _ _ _ noNested, q.source_rowid _ first src left,
    q.source_rowid _ second src right, Option.map_some, Option.bind_some, Option.all_some,
    window, possible, runs, Query.readyWith, Query.readiness, Query.readinessOn,
    Query.readinessWith, Query.overflowOn, Query.overflowOutcome, Query.listable,
    Query.listableOn, Query.headCertain, Query.refusesDistinct, Query.distinctSettled,
    Query.distinctRecordsCertain, Query.rankedRun, Query.rankedResults,
    Query.uniqueRecords, plain, bound, kept, ite_true, and_self]

end Belay.Sqlite.Model.Resolved
