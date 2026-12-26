module

public import Belay.Sqlite.Model.Expressions.Exec -- shake: keep
public import Belay.Sqlite.Model.Forms.Exec -- shake: keep
public import Belay.Sqlite.Model.Query.Eval.QueryOutputs
import Belay.Sqlite.Model.Query.Eval.QueryOperations
import Belay.Sqlite.Model.Resolution.Exec -- shake: keep
import Belay.Sqlite.Model.Values.Exec -- shake: keep

public section

set_option doc.verso true

/-! Expand indexed queries into a forest so evaluators can recurse on each use. -/

namespace Belay.Sqlite.Model.Resolved

/-- An ordered forest of query occurrences. Each use of a query has its own children. -/
inductive Occurrences where
  /-- No more queries at this level. -/
  | nil
  /-- One query, its nested queries, and the remaining queries at this level. -/
  | cons (query : Query) (children siblings : Occurrences)
  deriving DecidableEq

/-- The immediate query indices in evaluation order. A compound reads its terms. A block reads
one child per derived source, including repeated uses of the same index. -/
def Query.childIndices (query : Query) : List Nat :=
  match query.compound with
  | some terms => terms.first :: terms.rest.map Prod.snd
  | none => query.sources.filterMap fun join => match join.source with
    | .subquery index _ => some index
    | .table _ | .rowidTable _ | .initialTable _ | .each .. | .pragma _ => none

/-- Build siblings in the order of the supplied query and child-forest pairs. -/
def Occurrences.ofChildren (children : List (Query × Occurrences)) : Occurrences :=
  children.foldr (fun (q, cs) ss => .cons q cs ss) .nil

/-- Read the query of each sibling, without descending into its children. -/
def Occurrences.queries : Occurrences → List Query
  | .nil => []
  | .cons q _ ss => q :: ss.queries

/-- Expand each index in {name}`Query.childIndices` within the supplied depth. A missing index
or a path longer than the depth gives {name}`Option.none`. For example, at depth zero a leaf
gives {lean}`some Occurrences.nil`. Use the length of the query list for a full expansion. -/
def Query.expandChildren (subs : List Query) : Nat → Query → Option Occurrences
  | 0, q => if q.childIndices.isEmpty then some .nil else none
  | depth + 1, q => do
    let children ← q.childIndices.mapM fun index => do
      let child ← subs[index]?
      return (child, ← expandChildren subs depth child)
    return .ofChildren children

/-- Expand the root and all derived sources or compound terms. A missing edge or a cycle gives
{name}`Option.none`. An acyclic path through the query list visits at most its length in entries.
Expression subqueries have a separate coverage test. -/
def Query.expand? (query : Query) (subs : List Query) : Option Occurrences := do
  return .cons query (← Query.expandChildren subs subs.length query) .nil

/-- Whether this query is free of expression subqueries.
A dangling reference in an unused expression also excludes the statement. -/
def Query.withoutExpressionSubqueries (query : Query) : Bool :=
  !query.expressions.any (·.any Expr.namesSubquery)

/-- Whether the complete query list passes the expression check and the root expands.
For a block with no subqueries, supply an empty list. -/
def Query.nestedCoveredWith (query : Query) (subs : List Query) : Bool :=
  (query :: subs).all Query.withoutExpressionSubqueries && (query.expand? subs).isSome

/-!
# The run of a query for the readers that refuse an uncertain DISTINCT

The run of a query ({lit}`Query.run`) gives no fault when the records that {lit}`SELECT DISTINCT`
keeps depend on SQLite's plan: the meaning of the block permits each kept record (ADR 0035, D4).
The readers of a run that the meaning does not cover yet keep the refusal of today (ADR 0035,
D5, "Writes keep their refusals", and D11): {lit}`INSERT … SELECT`, a subquery (also a derived
source, a CTE, a view and a term of a compound) and the query step of a trigger program. They
read {lit}`Query.settledRun`, which adds the fault {lit}`Fault.may` for such a DISTINCT. A query
statement that the meaning does not cover reads the same test ({lit}`Query.distinctSettled`) in
its support check.

Two tests, by what the reader sees of the kept records:
- A reader that sees their order or their sort values reads the test of the records
  ({lit}`Query.distinctRecordsCertain`): a query statement, {lit}`INSERT … SELECT` (the order
  gives the rowids), a derived source, a CTE and a view (the outer query reads the rows in order),
  a scalar subquery (it reads the first row) and {lit}`IN` over a subquery with {lit}`LIMIT` or
  {lit}`OFFSET` (the window cuts the sorted records). With an index on the sort column, SQLite
  keeps a different member of a class than the first one in the order of the rows, and the result
  of each of these readers changes.
- A reader that sees only the kept rows as a bag reads the test of the result rows
  ({lit}`Query.distinctRowsCertain`): {lit}`EXISTS` (it reads whether a row exists, and the
  number of classes does not depend on the kept members), {lit}`IN` over a subquery without
  {lit}`LIMIT` and {lit}`OFFSET`, and the query step of a trigger program, whose rows nobody
  reads. This is the test of these readers before the meaning covered {lit}`SELECT DISTINCT`.
For a term of a compound the two tests agree, because a term has no {lit}`ORDER BY`.
In other queries the tests agree when the output cells determine the sort values.
-/

/-- Whether the records that {lit}`SELECT DISTINCT` keeps over the source rows {lit}`rows` are the
same in each order in which SQLite may read them, for a reader that sees the order and the sort
values of the kept records ({lit}`readsOrder`, the default) or only the kept rows as a bag: the
test of the evaluator ({name}`Query.distinctRecordsCertain`, or {name}`Query.distinctRowsCertain`
without {lit}`readsOrder`) on the query with its window bound to the values of the context
({name}`Query.bindWindow`). It is {lean}`true` for a compound query, whose own run does not read
the test, and for a window that does not bind. For example, it is {lean}`false` for
{lit}`SELECT DISTINCT c COLLATE NOCASE FROM t` over the values {lit}`'a'` and {lit}`'A'`, and
only with {lit}`readsOrder` for {lit}`SELECT DISTINCT c FROM t ORDER BY g` over the rows
{lit}`(1, 3)`, {lit}`(2, 2)` and {lit}`(1, 1)`. -/
def Query.distinctSettled (context : EvalContext) (query : Query) (rows : List (List Value))
    (readsOrder : Bool := true) : Bool :=
  match query.compound with
  | some _ => true
  | none => match query.bindWindow context.parameters with
    | none => true
    | some bound => if readsOrder then bound.distinctRecordsCertain context rows
      else bound.distinctRowsCertain context rows

/-- Whether a reader that the meaning does not cover refuses the run {lit}`run` of a query over
the source rows {lit}`rows` for its DISTINCT: the run has no fault and the DISTINCT is not settled
({name}`Query.distinctSettled`, with {lit}`readsOrder` as there). A run with the fault
{lean}`Fault.must` or {lean}`Fault.may` keeps its fault, so it is not refused here. This is the
one test of the readers that the meaning does not cover. -/
def Query.refusesDistinct (context : EvalContext) (query : Query) (rows : List (List Value))
    (run : QueryRun) (readsOrder : Bool := true) : Bool :=
  run.fault == .none && !query.distinctSettled context rows readsOrder

/-- The run of a query ({name}`Query.run`) for a reader that the meaning does not cover: the same
rows, overflow and mismatch, and the fault {lean}`Fault.may` where the reader refuses the
DISTINCT ({name}`Query.refusesDistinct`, with {lit}`readsOrder` as there). A fault
{lean}`Fault.must` or {lean}`Fault.may` of the run stays. -/
def Query.settledRun (context : EvalContext) (query : Query) (rows : List (List Value))
    (certificate : BlockCertificate := {}) (readsOrder : Bool := true) : QueryRun :=
  let run := query.run context rows certificate
  if query.refusesDistinct context rows run readsOrder then { run with fault := .may } else run

end Belay.Sqlite.Model.Resolved
