module

import Belay.Sqlite.Model.Resolution.Exec -- shake: keep
import Belay.Sqlite.Model.Values.Exec -- shake: keep
public import Belay.Sqlite.Model.Forms.Exec -- shake: keep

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
    | .table _ | .initialTable _ | .each .. | .pragma _ => none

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

end Belay.Sqlite.Model.Resolved
