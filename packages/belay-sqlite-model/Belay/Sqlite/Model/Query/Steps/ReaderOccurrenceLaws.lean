module

import all Belay.Sqlite.Model.Query.Eval.ExpressionLink
import all Belay.Sqlite.Model.Query.Eval.ExpressionTableRun
import all Belay.Sqlite.Model.Query.Eval.NestedQuery
import all Belay.Sqlite.Model.Query.Eval.QueryRun
import all Belay.Sqlite.Model.Query.Steps.ExpressionLinkLaws
import all Belay.Sqlite.Model.Query.Steps.NestedCheck
import all Belay.Sqlite.Model.Query.Steps.OccurrenceAgreementLaws
public import Belay.Sqlite.Model.Query.Eval.ExpressionLink
public import Belay.Sqlite.Model.Query.Eval.ExpressionTableRun
public import Belay.Sqlite.Model.Query.Eval.NestedQuery
public import Belay.Sqlite.Model.Query.Eval.QueryRun
public import Belay.Sqlite.Model.Query.Steps.NestedCheck
public import Belay.Sqlite.Model.Query.Steps.OccurrenceAgreementLaws

public section

set_option doc.verso true
/-! Properties inherited by every linked expression reader. -/

namespace Belay.Sqlite.Model.Resolved

/-- Each pair whose query and children satisfy a property contributes only occurrences
with that property. Induct on the pairs in written order. -/
private theorem all_children (P : Query → Prop) (xs : List (Query × Occurrences))
    (ok : ∀ x ∈ xs, P x.1 ∧ x.2.All P) : (Occurrences.ofChildren xs).All P := by
  induction xs with
  | nil => trivial
  | cons x xs ih => exact ⟨(ok x (by simp)).1, (ok x (by simp)).2,
      ih fun y hy => ok y (by simp [hy])⟩

/-- Every structural child of a successful reader expansion comes from the supplied
query list. Induct on fuel and follow the two successful lookups for each child. -/
private theorem all_readers (P : Query → Prop) (subs : List Query) (hs : ∀ t ∈ subs, P t)
    (n : Nat) (q : Query) {e : ExpressionExpansion} (h : q.expandReaders? subs n = some e) :
    e.children.All P := by
  induction n generalizing q e with
  | zero | succ _ =>
    rw [Query.expandReaders?] at h
    simp only [bind, Option.bind_eq_some_iff, pure, Pure.pure] at h
    obtain ⟨_, _, _, _, parts, hp, children, hc, _, _, _, _, _, _, _, _, eq⟩ := h
    cases eq
    apply all_children P children
    intro x hx
    obtain ⟨idx, _, got⟩ := mapM_option_mem _ _ _ hc x hx
    obtain ⟨item, found, result⟩ := Option.bind_eq_some_iff.mp got
    obtain ⟨part, hit, rfl⟩ := Option.map_eq_some_iff.mp found
    cases result
    obtain ⟨i, _, visit⟩ := mapM_option_mem _ _ _ hp _ (List.mem_of_find?_eq_some hit)
    obtain ⟨child, source, expanded⟩ := Option.bind_eq_some_iff.mp visit
    first
    | contradiction
    | obtain ⟨sub, below, eq⟩ := Option.bind_eq_some_iff.mp expanded
      cases eq
      exact ⟨hs _ (List.mem_of_getElem? source), by solve_by_elim⟩

/-- The root and each structural descendant satisfy any property of the root and all body
queries. Inspect the link and apply the corresponding expansion law. -/
theorem ExpressionRoot.all {q : Query} (p : ExpressionRoot q) (P : Query → Prop)
    (own : P q) (subs : ∀ t ∈ p.subs, P t) : p.tree.All P := by
  refine ⟨own, ?_, trivial⟩
  have h := p.linked
  unfold Query.expressionExpansion? at h
  split at h
  · rename_i r hr
    split at h
    · exact all_readers P _ subs _ _ h
    · rw [← Option.some.inj h]
      have same : r.subs = p.subs := by
        unfold Query.link? at hr
        split at hr <;> try contradiction
        split at hr <;> cases hr
        rfl
      exact (r.all P own (same ▸ subs)).2.1
  · exact all_readers P _ subs _ _ h

end Belay.Sqlite.Model.Resolved
