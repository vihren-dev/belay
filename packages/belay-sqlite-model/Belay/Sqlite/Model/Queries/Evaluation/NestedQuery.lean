import Belay.Sqlite.Model.Queries.Evaluation.QueryRun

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

/-- For every list of expanded children, the immediate queries keep their input order and
multiplicities. Proof sketch: each new pair adds its query at the head. -/
theorem Occurrences.queries_ofChildren (children : List (Query × Occurrences)) :
    (ofChildren children).queries = children.map Prod.fst := by
  induction children with
  | nil => rfl
  | cons pair rest ih => exact congrArg (pair.1 :: ·) ih

/-- Expand the outgoing edges. A leaf succeeds even when the remaining path length is zero. -/
private def expandChildren (subs : List Query) : Nat → Query → Option Occurrences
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
  return .cons query (← expandChildren subs subs.length query) .nil

/-- Erasing children after successful expansion gives the queries read at the requested indices.
Proof sketch: each successful lookup and expansion adds the same query to both lists. -/
private theorem lookup_children (subs : List Query) (expand : Query → Option Occurrences)
    (indices : List Nat) (pairs : List (Query × Occurrences))
    (ok : indices.mapM (fun i => do
      let q ← subs[i]?
      return (q, ← expand q)) = some pairs) :
    indices.mapM (fun i => subs[i]?) = some (pairs.map Prod.fst) := by
  induction indices generalizing pairs with
  | nil => simpa using congrArg (Option.map (List.map Prod.fst)) ok
  | cons i rest ih =>
    simp only [List.mapM_cons] at ok ⊢
    cases h : subs[i]? <;> simp [h] at ok ⊢
    rename_i q
    cases e : expand q <;> simp [e] at ok
    obtain ⟨tail, ht, hp⟩ := Option.bind_eq_some_iff.mp ok
    rw [← Option.some.inj hp]
    simp [ih tail ht]

/-- For every successful root expansion, the root's immediate children are precisely the
queries looked up in {name}`Query.childIndices` order. This includes duplicate edges.
Proof sketch: erase child forests from the successful traversal and use
{name}`Occurrences.queries_ofChildren`. -/
theorem Query.expand?_children (q : Query) (subs : List Query) (tree : Occurrences)
    (ok : q.expand? subs = some tree) :
    ∃ cs, tree = .cons q cs .nil ∧ q.childIndices.mapM (fun i => subs[i]?) = some cs.queries := by
  unfold Query.expand? at ok
  cases h : subs.length with
  | zero =>
    simp only [h, expandChildren] at ok
    split at ok <;> simp_all [List.isEmpty_iff]
    exact ⟨.nil, ok.symm, rfl⟩
  | succ depth =>
    simp only [h, expandChildren] at ok
    obtain ⟨cs, hc, ht⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨pairs, hp, he⟩ := Option.bind_eq_some_iff.mp hc
    refine ⟨cs, (Option.some.inj ht).symm, ?_⟩
    rw [← Option.some.inj he, Occurrences.queries_ofChildren]
    exact lookup_children _ _ _ _ hp

/-- A query without child indices expands to a single leaf for any query list.
Proof sketch: at either path bound the empty list of edges gives the empty forest. -/
theorem Query.expand?_leaf (q : Query) (subs : List Query) (leaf : q.childIndices = []) :
    q.expand? subs = some (.cons q .nil .nil) := by
  unfold Query.expand?
  cases subs <;> simp [expandChildren, leaf, Occurrences.ofChildren]

/-- Whether this query is free of expression subqueries.
A dangling reference in an unused expression also excludes the statement. -/
def Query.withoutExpressionSubqueries (query : Query) : Bool :=
  !query.expressions.any (·.any Expr.namesSubquery)

/-- Whether the complete query list passes the expression check and the root expands.
For a block with no subqueries, supply an empty list. -/
def Query.nestedCoveredWith (query : Query) (subs : List Query) : Bool :=
  (query :: subs).all Query.withoutExpressionSubqueries && (query.expand? subs).isSome

end Belay.Sqlite.Model.Resolved
