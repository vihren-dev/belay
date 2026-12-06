import Belay.Sqlite.Model.Queries.Evaluation.ExpressionLink

set_option doc.verso true

/-! Structural links embed in the expression linker with the same occurrences. -/

namespace Belay.Sqlite.Model.Resolved

/-- All readers belong to the list checked by the linker. Inspect the reader constructor
and simplify membership in {name}`ExpressionReader.all`. -/
theorem ExpressionReader.mem_all (r : ExpressionReader) : r ∈ ExpressionReader.all := by
  cases r <;> simp [all]

/-- If no deciding operand in the statement names a subquery, a structural link gives the same
children, no expression bodies, no lowest enclosing read, and the height of the child forest.
Rewrite the expansion with
the supplied link. -/
theorem Query.expressionExpansion?_of_link {q : Query} {subs : List Query} {root : LinkedRoot q}
    (linked : q.link? subs = some root)
    (clean : (q :: subs).any Query.decidingReads = false) :
    q.expressionExpansion? subs = some ⟨root.children, [], none, root.children.height⟩ := by
  simp [expressionExpansion?, linked, clean]

/-- If no deciding operand in the statement names a subquery, the expression linker accepts
the structural link with the same child forest.
The structural expansion supplies no expression bodies, so its descriptor check is vacuous. -/
theorem Query.linkReaders?_of_link {q : Query} {subs : List Query} {r : LinkedRoot q}
    (linked : q.link? subs = some r)
    (clean : (q :: subs).any Query.decidingReads = false) :
    ∃ p, q.linkReaders? subs = some p ∧ p.expansion.children = r.children ∧
      p.expansion.bodies = [] := by
  have h := q.expressionExpansion?_of_link linked clean
  let p : ExpressionRoot q := ⟨subs, _, h, by simp⟩
  refine ⟨p, ?_, rfl, rfl⟩
  unfold linkReaders?
  split
  · simp_all
  · rename_i e he
    have eq := Option.some.inj (he.symm.trans h)
    subst e
    simp [p]

/-- Removing duplicate keys keeps the accumulated keys distinct when they start distinct. -/
private theorem uniqueKeys {α β} [BEq β] [LawfulBEq β] (key : α → β) (xs acc : List α)
    (ok : (acc.map key).Nodup) :
    ((List.eraseDupsBy.loop (fun a b => key a == key b) xs acc).map key).Nodup := by
  induction xs generalizing acc with
  | nil =>
    simpa [List.eraseDupsBy.loop, List.map_reverse] using
      (List.reverse_perm (acc.map key)).nodup_iff.mpr ok
  | cons x xs ih =>
    unfold List.eraseDupsBy.loop
    split
    · exact ih _ ok
    · apply ih
      simp_all
      grind
/-- Each successful expansion removes duplicate descriptor indices at its final step. -/
private theorem unique_expansion {subs : List Query} {n : Nat} {q : Query}
    {e : ExpressionExpansion} (h : q.expandReaders? subs n = some e) :
    (e.bodies.map ExpressionBody.index).Nodup := by
  rw [Query.expandReaders?] at h
  simp only [bind, Option.bind_eq_some_iff, pure, Pure.pure] at h
  repeat' obtain ⟨_, _, h⟩ := h
  exact uniqueKeys ExpressionBody.index _ [] (by simp)
/-- Each descriptor index occurs only once in a linked root. The structural shortcut has
no descriptors. The expansion removes duplicate indices. -/
theorem ExpressionRoot.unique_indices {q : Query} (p : ExpressionRoot q) :
    (p.expansion.bodies.map ExpressionBody.index).Nodup := by
  have h := p.linked
  unfold Query.expressionExpansion? at h
  split at h
  · split at h
    · exact unique_expansion h
    · rw [← Option.some.inj h]; exact .nil
  · exact unique_expansion h

/-- Any two descriptors of a root with equal indices are equal. Their equal keys occur
at one position by {name}`ExpressionRoot.unique_indices`. -/
theorem ExpressionRoot.body_eq {q : Query} (p : ExpressionRoot q) {a b : ExpressionBody}
    (ha : a ∈ p.expansion.bodies) (hb : b ∈ p.expansion.bodies) (h : a.index = b.index) :
    a = b := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hb
  have same := p.unique_indices.getElem_inj (i := i) (j := j)
    (hi := by simpa) (hj := by simpa)
  simp only [List.getElem_map] at same
  cases same.mp h
  rfl

end Belay.Sqlite.Model.Resolved
