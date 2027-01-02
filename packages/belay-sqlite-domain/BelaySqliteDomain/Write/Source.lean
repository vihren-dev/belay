module

public import BelaySqliteDomain.Write.Types
public import BelaySqliteDomain.Support.Rank

@[expose] public section

set_option doc.verso true

/-! A source records its ordered rows and the failure, if any, after them.
A pull consumer can see a prefix before failure. A collector sees no such rows.
Limits on the number of source orders preserve gaps in the supported profile. -/

namespace Belay.Sqlite.Model.Resolved
open Bags

/-- The tie groups of a query's result rows: the records ({name}`Query.uniqueRecords`) in the
stable order of {name}`Query.recordOrder`, cut into the longest runs that the {lit}`ORDER BY`
terms do not separate ({name}`Bags.Ranked.rankLists`), each run as the list of its result rows.
Without {lit}`ORDER BY`, all the rows are one group. -/
def Query.tieGroupRows (context : EvalContext) (query : Query) (rows : List (List Value)) :
    List (List (List Value)) :=
  (Bags.Ranked.rankLists query.recordOrder (query.uniqueRecords context rows)).map (·.map Prod.fst)

/-- Whether the query reads one table by a scan, row by row, without a step that holds rows back: one
table as the only source, no compound, no aggregate, no {lit}`DISTINCT`, no {lit}`ORDER BY`, and no
{lit}`OFFSET` (after the binding of a parameter of the window, {name}`Query.bindWindow`). SQLite then evaluates the {lit}`WHERE` condition and the result columns of each row
when it reads the row, so the first row that fails stops the production. -/
def Query.scansRows (query : Query) : Bool :=
  query.compound.isNone && !query.aggregate && query.groupBy.isEmpty && query.distinct.isNone &&
    query.orderBy.isEmpty && query.offset == 0 &&
    (match query.sources with
      | [join] => (match join.source with
        | .table _ => true
        | .initialTable _ | .each .. | .subquery .. | .pragma _ => false)
      | [] | _ :: _ :: _ => false)

/-- The fault of reading one source row of a query that {name}`Query.scansRows`: the fault of the
{lit}`WHERE` condition, else, for a row that it keeps, the fault of the result columns. -/
def Query.rowFault (context : EvalContext) (query : Query) (row : List Value) : Fault :=
  let columns := (query.columns.flatMap Output.scalars).foldl (fun fault term => fault.join (term.evaluate context row).2) Fault.none
  match query.filter with
  | none => columns
  | some condition =>
    let (value, fault) := condition.evaluate context row
    if fault != .none then fault else if truthy value then columns else .none

/-- Whether the query gives its rows in an order that the model describes without a choice of
SQLite: a total {lit}`ORDER BY`, where the rows of each group of equal sort keys are the same row. -/
def Query.totallyOrdered (context : EvalContext) (query : Query) (rows : List (List Value)) : Bool :=
  !query.orderBy.isEmpty && (query.tieGroupRows context rows).all fun group => group.eraseDups.length ≤ 1

/-- Whether a {lit}`WHERE` condition has an {lit}`OR`, which SQLite may answer with several indexes
one after the other. -/
def Query.hasOrCondition (query : Query) : Bool :=
  query.filter.any (·.any fun term => term matches .or ..)

/-- Whether the budget can pay for every permutation of the given number of rows.
Divide the available units before each recursive call. For example, two rows need two units.
Use zero units to decline every enumeration. -/
def ordersFit (units : Nat) : Nat → Bool
  | 0 => units != 0
  | n + 1 => n + 1 ≤ units && ordersFit (units / (n + 1)) n

/-- Enumerate arrangements in group order. An empty ranking permits the empty list. -/
def groupOrders {α : Type} : List (List α) → List (List α)
  | [] => [[]]
  | g :: gs =>
    let tails := groupOrders gs
    (permutationsOf g).flatMap fun first => tails.map (first ++ ·)

/-- The work available to an expression listing in statement dispatch. A caller of
the lister can supply a smaller budget to limit the number of generated choices and cells. -/
def expressionListingBudget : Nat := 4096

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

/-- Prefer a permitted sample, keeping all other possible answers.
When a grouped scan uses a sorter, SQLite visits groups in key order. -/
def preferOrder {α : Type} [DecidableEq α] (sample : α) (orders : List α) : List α :=
  if sample ∈ orders then sample :: orders.erase sample else orders

/-- On a grouped query without explicit ordering, prefer the traversal
of a grouping sorter. Check membership so this heuristic cannot change
the set of visible orders. Use the stable sample for other queries. -/
def Query.preferredOrdersUsing (context : EvalContext) (query : Query) (rows : List (List Value))
    (orders : List (List (List Value))) :
    List (List (List Value)) :=
  if query.groupBy.isEmpty || !query.orderBy.isEmpty then orders
  else
    let sorted := { query with orderBy := query.groupBy.map fun (expr, collation) =>
      { key := .expression expr, collation } }
    preferOrder (sorted.results context rows) orders

/-- For an input with unspecified order, require a settled block without
order-dependent failures. LIMIT zero needs no rows. A window type mismatch
occurs before delivery. Only a source-free statement can otherwise report
its sampled failure here. Compound order, unresolved upstream choices and
an exhausted enumeration budget limit this listing. They do not establish
a SQL failure or absence of a particular answer. Supply the visible orders
of each bound window through {lit}`preferred`. -/
def Query.windowProductionsUsing (context : EvalContext) (query : Query) (source : SourceRows)
    (streaming : Bool) (preferred : Query → List (List (List Value))) : Option (List SourceProduction) := do
  let sample ← query.productionOver context source streaming
  if sample.failure.isSome then
    guard (sample.rows.isEmpty && (query.sources.isEmpty && query.compound.isNone ||
      sample.failure == some .datatypeMismatch))
    return [sample]
  let bound ← query.bindWindow context.parameters
  if bound.limit == some 0 then return [sample]
  guard ((query.settledRun context source.rows).fault == .none)
  if let some compound := query.compound then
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
  return (preferred bound).map fun rows => { rows, failure := none }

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
a gap for just that order. A modeled SQL failure is a present production.
Use {lit}`listWindow` for the orders of a settled window. -/
def Query.productionAttemptsUsing (context : EvalContext) (query : Query) (database : Database)
    (streaming : Bool) (listWindow : SourceRows → Option (List SourceProduction)) :
    Option (List (Option SourceProduction)) :=
  (query.source context database).bind fun source =>
    if query.aggregate && (!query.listableOn context source.rows ||
        (query.overflowOn context source.rows).isNone) then
      query.aggregateAttempts context source streaming
    else
    let window := fun _ : Unit =>
      (listWindow source).map (List.map some)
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

end Belay.Sqlite.Model.Resolved
