import Belay.Sqlite.Model.Queries.Evaluation.ExpressionLink

set_option doc.verso true

/-! Structural links embed in the expression linker with the same occurrences. -/

namespace Belay.Sqlite.Model.Resolved

/-- All readers belong to the list checked by the linker. Inspect the reader constructor
and simplify membership in {name}`ExpressionReader.all`. -/
theorem ExpressionReader.mem_all (r : ExpressionReader) : r ∈ ExpressionReader.all := by
  cases r <;> simp [all]

/-- Every successful structural link gives the same children, no expression bodies, no
lowest enclosing read, and the height of the child forest. Rewrite the expansion with
the supplied link. -/
theorem Query.expressionExpansion?_of_link {q : Query} {subs : List Query} {root : LinkedRoot q}
    (linked : q.link? subs = some root) :
    q.expressionExpansion? subs = some ⟨root.children, [], none, root.children.height⟩ := by
  simp [expressionExpansion?, linked]

/-- The expression linker accepts every structural link with the same child forest.
The structural expansion supplies no expression bodies, so its descriptor check is vacuous. -/
theorem Query.linkReaders?_of_link {q : Query} {subs : List Query} {r : LinkedRoot q}
    (linked : q.link? subs = some r) :
    ∃ p, q.linkReaders? subs = some p ∧ p.expansion.children = r.children ∧
      p.expansion.bodies = [] := by
  have h := q.expressionExpansion?_of_link linked
  let p : ExpressionRoot q := ⟨subs, _, h, by simp⟩
  refine ⟨p, ?_, rfl, rfl⟩
  unfold linkReaders?
  split
  · simp_all
  · rename_i e he
    have eq := Option.some.inj (he.symm.trans h)
    subst e
    simp [p]

end Belay.Sqlite.Model.Resolved
