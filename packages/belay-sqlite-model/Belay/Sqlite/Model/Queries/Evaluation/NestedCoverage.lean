import Belay.Sqlite.Model.Queries.Evaluation.NestedQuery
import Belay.Sqlite.Model.Schema.Dispatch.QueryReadiness

set_option doc.verso true

/-! Relate nested coverage to the coverage test for a single resolved block. -/

namespace Belay.Sqlite.Model.Resolved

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
