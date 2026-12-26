module

public import Belay.Sqlite.Model.Catalog.Exec -- shake: keep
public import Belay.Sqlite.Model.Query.Calm.QueryReadiness
public import Belay.Sqlite.Model.Query.Eval.PossibleSources
public import Belay.Sqlite.Model.Query.Eval.NestedQuery

public import Belay.Sqlite.Model.Query.Steps.ExpressionListings
public import Belay.Sqlite.Model.Query.Steps.BlockCertainty

public section

set_option doc.verso true

namespace Belay.Sqlite.Model

/-! The rows that the query of an INSERT produces and the failure that ends them (ADR 0019, D4,
amended 2026-10-25; task {lit}`20261024-table-rebuild`). SQLite runs an independent query as a
coroutine that the INSERT pulls from, so a row is written before the next row is read. A query that
reads the written table, an INSERT trigger and {lit}`RETURNING` make SQLite collect the whole query
in a temporary table first ({lit}`useTempTable` of {lit}`sqlite3Insert`). So a source failure after
some rows either follows their writes or happens before any write.

The model describes the orders that it can state. A query with a total {lit}`ORDER BY` has one
order. A query of one table without {lit}`ORDER BY` has the orders of
{name}`Belay.Sqlite.Model.Table.accessOrders`. For ties, the window can select different rows
even when only one row reaches the consumer. -/

/-- The errors that the query of an INSERT can end its production with: a datatype mismatch, an
integer overflow, and the error of a function. None of them is a constraint error. -/
inductive SourceFailure where
  /-- A datatype mismatch of a query. -/
  | datatypeMismatch
  /-- An integer overflow of a query. -/
  | integerOverflow
  /-- The error of a function call of a query. -/
  | functionError
  deriving DecidableEq

/-- The error of the statement for a failure of its query. -/
def SourceFailure.toError : SourceFailure → ExecutionError
  | .datatypeMismatch => .datatypeMismatch
  | .integerOverflow => .integerOverflow
  | .functionError => .functionError

/-- The rows that a query produces and the failure that follows them: the rows that the INSERT
receives before the query fails, in order, and the error that ends the production, none for a query
that ends normally. For example, a query that gives two rows and then fails with an integer overflow is
{lean}`({ rows := [[.integer 1], [.integer 2]], failure := some .integerOverflow } : SourceProduction)`. -/
structure SourceProduction where
  /-- The rows before the failure, or all rows. -/
  rows : List (List Value)
  /-- The error that stops the production after {lit}`rows`, or none. -/
  failure : Option SourceFailure
  deriving DecidableEq

namespace Resolved

/-- The production of a query over the source rows, in one order of reading them: a query that
cannot fail gives its rows ({name}`Query.settledRun`, which refuses a {lit}`SELECT DISTINCT` whose
kept records SQLite's plan chooses). A failure that SQLite finds before it gives a row is
a production without rows: a window value that is no integer, the overflow of an aggregate without
{lit}`GROUP BY`, which SQLite computes after all rows, and a failing query without {lit}`FROM`. A
query that {name}`Query.scansRows` (after the binding of its window) and fails in one row gives the rows before that row when
{lit}`streaming`, else none, because SQLite then collects all rows first. A fault that the model does not describe is none,
and so is a fault of reading the source rows themselves ({name}`SourceRows.fault`). -/
def Query.productionOver (context : EvalContext) (query : Query) (source : SourceRows) (streaming : Bool) :
    Option SourceProduction :=
  let run := query.settledRun context source.rows
  if source.fault != .none then none
  else if run.mismatch then some { rows := [], failure := some .datatypeMismatch }
  else if run.overflow then (if query.groupBy.isEmpty then some { rows := [], failure := some .integerOverflow } else none)
  else if run.fault == .must then some { rows := [], failure := some .functionError }
  else if run.fault == .none then some { rows := run.rows, failure := none }
  else if query.filter.any (·.mayFailOn context []) then none
  else match query.bindWindow context.parameters with
    | none => none
    | some bound =>
      if !bound.scansRows then none else
      let faults := source.rows.map (bound.rowFault context)
      if faults.any (· == .may) then none
      else match faults.findIdx? (· == .must) with
        | none => none
        | some failing =>
          let before := (bound.run context (source.rows.take failing)).rows
          let reached := match bound.limit with | some limit => limit ≤ before.length | none => false
          if bound.limit == some 0 || reached then some { rows := before.take (bound.limit.getD before.length), failure := none }
          else some { rows := if streaming then before else [], failure := some .functionError }

/-- Divide the remaining budget by the number of ordered selections
of the retained positions of a tie. A single position costs the size
of the group, independent of how many preceding positions were skipped. -/
def selectionUnits (units width : Nat) : Nat → Nat
  | 0 => units
  | n + 1 => if width > units then 0 else selectionUnits (units / width) (width - 1) n

/-- Can the producer enumerate the visible orders? Charge each rank
only for the rows that reach the consumer. Zero units decline enumeration. -/
def visibleOrdersFit (units skip : Nat) (keep : Option Nat) : List (List (List Value)) → Bool
  | [] => units != 0
  | group :: rest =>
    let n := group.length
    let used := min (n - skip) (keep.getD n)
    let left := selectionUnits units n used
    left != 0 && visibleOrdersFit left (skip - n) (keep.map (· - used)) rest

/-- Enumerate complete successful outputs of a bound block over stable
source rows. Use only after checking faults and choices upstream of sorting.
The window chooses the surviving members of each tie before the consumer
orders them. The stable sample comes first. For example, LIMIT 1 on a tie
can yield any one member. Allowing all tie orders avoids a planner model
but can prevent a proof that a particular index yields a unique answer. -/
def Query.visibleOrders (context : EvalContext) (query : Query) (rows : List (List Value)) :
    List (List (List Value)) :=
  (query.results context rows :: (query.possibleResults context rows).flatMap fun rank =>
    groupOrders (List.map (Bags.Bag.sample rowOrder) rank)).eraseDups

/-- Prefer a permitted sample, keeping all other possible answers.
When a grouped scan uses a sorter, SQLite visits groups in key order. -/
def preferOrder {α : Type} [DecidableEq α] (sample : α) (orders : List α) : List α :=
  if sample ∈ orders then sample :: orders.erase sample else orders

/-- On a grouped query without explicit ordering, prefer the traversal
of a grouping sorter. Check membership so this heuristic cannot change
the set of visible orders. Use the stable sample for other queries. -/
def Query.preferredOrders (context : EvalContext) (query : Query) (rows : List (List Value)) :
    List (List (List Value)) :=
  let orders := query.visibleOrders context rows
  if query.groupBy.isEmpty || !query.orderBy.isEmpty then orders
  else
    let sorted := { query with orderBy := query.groupBy.map fun (expr, collation) =>
      { key := .expression expr, collation } }
    preferOrder (sorted.results context rows) orders

/-- Without an outer sort, SQLite concatenates UNION ALL terms from
left to right. A term with a settled bag of at most one row introduces
no internal ordering choice. This also covers literal VALUES rows. -/
def Query.fixedConcatenation (context : EvalContext) (query : Query) (source : SourceRows) : Bool :=
  query.orderBy.isEmpty && query.compound.any fun compound =>
    compound.rest.all (fun entry => entry.1 == .unionAll) &&
    compound.terms.all fun index =>
      let run := context.subqueries index (source.rows.headD [])
      run.rowsCertain && run.ending == .done && run.rows.length ≤ 1

/-- For an input with unspecified order, require a settled block without
order-dependent failures. LIMIT zero needs no rows. A window type mismatch
occurs before delivery. Only a source-free statement can otherwise report
its sampled failure here. Compound order, unresolved upstream choices and
an exhausted enumeration budget limit this listing. They do not establish
a SQL failure or absence of a particular answer. -/
def Query.windowProductions (context : EvalContext) (query : Query) (source : SourceRows)
    (streaming : Bool) : Option (List SourceProduction) := do
  let sample ← query.productionOver context source streaming
  if sample.failure.isSome then
    guard (sample.rows.isEmpty && (query.sources.isEmpty && query.compound.isNone ||
      sample.failure == some .datatypeMismatch))
    return [sample]
  let bound ← query.bindWindow context.parameters
  if bound.limit == some 0 then return [sample]
  guard ((query.settledRun context source.rows).fault == .none)
  if let some compound := query.compound then
    if query.fixedConcatenation context source then return [sample]
    -- A settled compound has fixed representatives. Each term must
    -- also supply a fixed bag before we permute the outer ties.
    guard (compound.terms.all fun index =>
      let run := context.subqueries index (source.rows.headD [])
      run.rowsCertain && run.ending == .done)
  else
    guard (query.listableOn context source.rows)
  if query.totallyOrdered context source.rows then return [sample]
  guard (visibleOrdersFit expressionListingBudget bound.offset bound.limit
    (bound.tieGroupRows context source.rows))
  return (bound.preferredOrders context source.rows).map fun rows => { rows, failure := none }

/-- For a single ungrouped aggregate, enumerate the input orders when
the aggregate itself can distinguish them. {lit}`COUNT(*)` is independent of
order. Bare columns or a second call can make independent choices,
so permuting the input alone would give an incomplete answer. -/
def Query.aggregateAttempts (context : EvalContext) (query : Query) (source : SourceRows)
    (streaming : Bool) : Option (List (Option SourceProduction)) := do
  guard (query.compound.isNone && query.groupBy.isEmpty && query.orderBy.isEmpty &&
    query.having.isNone && query.filter.isNone)
  let calls ← query.columns.filterMapM fun
    | .scalar _ => none
    | .aggregate call =>
      match call with
      | .countRows => some none
      | .count _ | .sum _ | .avg _ | .min .. | .max .. | .total _
      | .jsonGroupArray .. | .jsonGroupObject .. | .groupConcat .. => some (some call)
  guard (calls.length == 1 && ordersFit expressionListingBudget source.rows.length)
  return (Bags.permutationsOf source.rows).map fun rows =>
    query.productionOver context { source with rows } streaming

/-- Resolve the source once and evaluate each candidate order independently.
An outer absence means the source cannot be listed. An absent entry marks
a gap for just that order. A modeled SQL failure is a present production. -/
def Query.productionAttempts (context : EvalContext) (query : Query) (database : Database)
    (streaming : Bool) : Option (List (Option SourceProduction)) :=
  (query.source context database).bind fun source =>
    if query.aggregate && (!query.listableOn context source.rows ||
        (query.overflowOn context source.rows).isNone) then
      query.aggregateAttempts context source streaming
    else
    let window := fun _ : Unit =>
      (query.windowProductions context source streaming).map (List.map some)
    match query.sources, query.compound with
    | [{ source := .table position, .. }], none =>
      (database.table position).bind fun table =>
        let orders := Table.accessOrders database.catalog position table
        let ordered := query.totallyOrdered context source.rows
        let free := query.orderBy.isEmpty && query.groupBy.isEmpty && !(query.hasOrCondition && orders.length > 1)
        if !ordered && !free then window ()
        else
          some ((if ordered then [source] else orders.map fun order => { source with rows := order.map Row.values }).map
            fun candidate => query.productionOver context candidate streaming)
    | _, _ => window ()

/-- The complete listing for proofs that need coverage of every order.
When an entry is missing, use {name}`Query.productionAttempts` for the
available witnesses. Identical complete productions need only one replay. -/
def Query.productions (context : EvalContext) (query : Query) (database : Database)
    (streaming : Bool) : Option (List SourceProduction) := do
  let attempts ← query.productionAttempts context database streaming
  return (← attempts.mapM id).eraseDups

/-- For a fault-free nonaggregate block, CTAS assigns observable rowids
to the permitted arrangements of the ranked answer. In particular, even
a table with no index can give more than one assignment. If enumeration
exceeds the window budget, retain the successful sample with an explicit
gap. The symbolic path can represent an entire free group instead.
Keep the ordinary producer for source faults and aggregate choices. -/
def Query.copyAttempts (context : EvalContext) (query : Query) (database : Database) :
    Option (List (Option SourceProduction)) := do
  let source ← query.source context database
  if !query.aggregate && query.compound.isNone && query.listableOn context source.rows &&
      (query.settledRun context source.rows).fault == .none then
    if let some sample := query.productionOver context source true then
      if sample.failure.isNone then
        match query.windowProductions context source true with
        | some orders => return orders.map some
        | none => return [some sample, none]
  query.productionAttempts context database true

end Resolved
end Belay.Sqlite.Model
