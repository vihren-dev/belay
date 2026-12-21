module

import Belay.Sqlite.Model.Forms.QuerySourceLaws
import Belay.Sqlite.Model.Query.Eval.PlainScanLaws
import Belay.Sqlite.Model.Query.Eval.InsertSelectSource
import Belay.Sqlite.Model.Query.Eval.SourceScanOrders
import Belay.Sqlite.Model.Query.Calm.QueryPlainLaws
import Belay.Sqlite.Model.Query.Eval.QueryWindowLaws
import Belay.Sqlite.Model.Query.Eval.SettledRunLaws
public import Belay.Sqlite.Model.Mutation.Writes.InsertSelectSource
import all Belay.Sqlite.Model.Mutation.Writes.InsertSelectSource
import Belay.Sqlite.Model.Query.Eval.FirstTableSourceLaws

public section

set_option doc.verso true

/-! The productions of a plain scan (ADR 0017, S6; task {lit}`20261027-schema-script-laws`). The query
of an INSERT that only selects columns of one table, with an optional {lit}`WHERE` condition, no fallible
call and no subquery fault, cannot fail. Each order in which SQLite may read the table
({lit}`Table.accessOrders`) gives the rows that the query selects from that order, and no failure. When the
orders give equal rows, the production is certain: one production, with no failure. -/

namespace Belay.Sqlite.Model

/-- For every quiet context with certain subquery rows, query of the first source of a table that is no compound and has no ordering,
grouping, aggregation, {lit}`DISTINCT` or window parameter, and no fallible call, database
that has the table at that position, and choice of streaming: if the condition does not have an
{lit}`OR` while the table has several access orders (a condition that SQLite may answer with several
indexes), the productions of the query ({name}`Resolved.Query.productions`) are the rows that the query
selects from each access order of the table ({name}`Table.accessOrders`), each once, with no failure.
Proof sketch: the source rows of the query are the rows of the table in scan order
({name}`Resolved.Query.source_first`); the run over the rows of each order has no fault, mismatch or overflow
({name}`Resolved.Query.run_quiet`; without {lit}`DISTINCT` the settled run is the run,
{name}`Resolved.Query.settledRun_of_settled`), so each order gives its results without a failure. -/
theorem Resolved.Query.productions_scan (context : Resolved.EvalContext) (query : Resolved.Query) (database : Database)
    (position : Nat) (table : Table) (streaming : Bool) (sources : query.sources = [Resolved.QuerySource.first position])
    (single : query.compound = none) (unordered : query.orderBy = [])
    (ungrouped : query.groupBy = []) (noAggregate : query.aggregate = false) (noDistinct : query.distinct = none)
    (limitParameter : query.limitParameter = none) (offsetParameter : query.offsetParameter = none)
    (plain : query.expressions.all (!·.any Resolved.Expr.isFallibleCall) = true)
    (quiet : context.Quiet)
    (certain : context.Certain) (present : database.table position = some table)
    (noChoice : (query.hasOrCondition && decide ((Table.accessOrders database.catalog position table).length > 1)) = false) :
    query.productions context database streaming =
      some (((Table.accessOrders database.catalog position table).map fun order =>
        ({ rows := query.results context (order.map Row.values), failure := none } : SourceProduction)).eraseDups) := by
  have source := Resolved.Query.source_first context query database position table sources present
  unfold Resolved.Query.productions
  rw [source]
  simp only [Option.bind_some, sources, Resolved.QuerySource.first_eq]
  have ordered : query.totallyOrdered context (sourceRows table) = false := by
    exact Resolved.Query.totallyOrdered_of_unordered context _ unordered
  have each : ∀ order : List Row, query.productionOver context
      { rows := order.map Row.values, width := table.shape.columns.length, fault := Fault.none } streaming =
      some { rows := query.results context (order.map Row.values), failure := none } := by
    intro order
    have settled : query.distinctSettled context (order.map Row.values) = true := by
      rw [Resolved.Query.distinctSettled_single _ single
        (Resolved.Query.bindWindow_literal context.parameters query limitParameter offsetParameter)]
      exact Resolved.Query.distinctRecordsCertain_of_none context _ noDistinct
    simp [Resolved.Query.productionOver, Resolved.Query.settledRun_of_settled settled,
      Resolved.Query.run_quiet context quiet certain single limitParameter offsetParameter plain
        (Resolved.Query.fails_of_nonaggregate context _ noAggregate)]
  rw [ordered]
  simp only [single, present, Option.bind_some, unordered, ungrouped, List.isEmpty_nil,
    Bool.not_false, Bool.true_and, Bool.not_true, noChoice, Bool.false_eq_true, ite_false]
  rw [List.mapM_map]
  simp only [Function.comp_def, each]
  have mapped : ∀ orders : List (List Row), orders.mapM
      (fun order => some ({ rows := query.results context (order.map Row.values), failure := none } : SourceProduction)) =
      some (orders.map fun order => { rows := query.results context (order.map Row.values), failure := none }) := by
    intro orders
    induction orders with
    | nil => rfl
    | cons order rest ih => simp [List.mapM_cons, ih]
  rw [mapped]
  rfl

/-- For every quiet context with certain subquery rows, query as in {name}`Resolved.Query.productions_scan`, and database
whose table at that position has one access order, the scan ({name}`Table.accessOrders`), the productions of
the query ({name}`Resolved.Query.productions`) are exactly one: the rows that the query selects from the table in scan
order, with no failure. The production is certain. Proof sketch: {name}`Resolved.Query.productions_scan` with
one order, which has no choice for a condition with {lit}`OR`. -/
theorem Resolved.Query.productions_scan_single (context : Resolved.EvalContext) (query : Resolved.Query)
    (database : Database) (position : Nat) (table : Table) (streaming : Bool)
    (sources : query.sources = [Resolved.QuerySource.first position]) (single : query.compound = none) (unordered : query.orderBy = [])
    (ungrouped : query.groupBy = []) (noAggregate : query.aggregate = false) (noDistinct : query.distinct = none)
    (limitParameter : query.limitParameter = none) (offsetParameter : query.offsetParameter = none)
    (plain : query.expressions.all (!·.any Resolved.Expr.isFallibleCall) = true) (quiet : context.Quiet)
    (certain : context.Certain)
    (present : database.table position = some table)
    (oneOrder : Table.accessOrders database.catalog position table = [table.scanRows]) :
    query.productions context database streaming =
      some [{ rows := query.results context (sourceRows table), failure := none }] := by
  rw [query.productions_scan context database position table streaming sources single unordered ungrouped
    noAggregate noDistinct limitParameter offsetParameter plain quiet certain present
    (by rw [oneOrder]; simp), oneOrder, Resolved.sourceRows_eq]
  rfl

/-- A source failure retains its error category during insertion.
Proof sketch: inspect each of the three query failure constructors. -/
theorem SourceFailure.toError_eq (failure : SourceFailure) :
    failure.toError = match failure with
      | .datatypeMismatch => .datatypeMismatch
      | .integerOverflow => .integerOverflow
      | .functionError => .functionError := by
  cases failure <;> rfl

end Belay.Sqlite.Model
