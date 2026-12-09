import Belay.Sqlite.Model.Queries.Evaluation.NestedQuery
import Belay.Sqlite.Model.Schema.Dispatch.QueryReadiness

set_option doc.verso true

/-! Prove which children query expansion produces and when a covered block passes nested
coverage. -/

namespace Belay.Sqlite.Model.Resolved

/-- For every list of expanded children, the immediate queries keep their input order and
multiplicities. Proof sketch: each new pair adds its query at the head. -/
theorem Occurrences.queries_ofChildren (children : List (Query × Occurrences)) :
    (ofChildren children).queries = children.map Prod.fst := by
  induction children with
  | nil => rfl
  | cons pair rest ih => exact congrArg (pair.1 :: ·) ih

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

/-- Each query accepted by {name}`Query.coveredWith` passes {name}`Query.nestedCoveredWith`
if an empty query list implies that the root has no expression subquery.
A dangling scalar subquery at index zero with an empty list passes {name}`Query.coveredWith`.
Proof sketch: {name}`Query.coveredWith` forces an empty list and a block without derived sources.
That block expands to a leaf. -/
theorem Query.nestedCoveredWith_of_coveredWith (q : Query) (subs : List Query)
    (resolved : subs = [] → q.withoutExpressionSubqueries = true)
    (covered : q.coveredWith subs = true) : q.nestedCoveredWith subs = true := by
  simp only [Query.coveredWith, Bool.and_eq_true, List.isEmpty_iff, Option.isNone_iff_eq_none,
    List.all_eq_true] at covered
  obtain ⟨⟨rfl, block⟩, plain⟩ := covered
  have leaf : q.childIndices = [] := by
    simp only [Query.childIndices, block, List.filterMap_eq_nil_iff]
    intro join mem
    specialize plain join mem
    cases h : join.source <;> simp_all [Source.isSubquery]
  simp [Query.nestedCoveredWith, resolved rfl, q.expand?_leaf [] leaf]

end Belay.Sqlite.Model.Resolved
