module

public import Belay.Core.Effects.Requests
import all Belay.Core.Effects.Requests

public section

set_option doc.verso true

/-! Freshness depends only on the scopes and counters retained along one execution. -/

namespace Belay.Core.Effects
namespace RequestMap

/-- Read back an insertion. Different keys retain the previous value.
Proof sketch: if the first branches coincide, compare the smaller keys.
The quotient and remainder together determine the full key. -/
private theorem get_put (m : RequestMap α) (k j : Nat) (x d : α) :
    get (put m k x) j d = if k = j then x else get m j d := by
  induction k using Nat.strongRecOn generalizing m j with
  | ind k ih =>
    cases k with
    | zero => cases j <;> rw [get, put, get] <;> simp [parts]
    | succ k =>
      cases j with
      | zero => rw [get, put, get]; by_cases a : k % 2 == 0 <;> simp [parts, a]
      | succ j =>
        rw [get, put, get]
        by_cases a : k % 2 == 0 <;> by_cases b : j % 2 == 0 <;>
          simp only [a, b, ite_true, ite_false, Bool.false_eq_true, parts, Nat.succ.injEq]
        all_goals try rw [ih (k / 2) (by omega)]
        all_goals simp only [beq_iff_eq] at a b
        all_goals repeat' first | rfl | omega | split

end RequestMap

namespace RequestRoots

/-- Consecutive automatic invocations have distinct paths for any allocator. -/
theorem automatic_fresh (r : RequestRoots) :
    r.automatic.1.path ≠ r.automatic.2.automatic.1.path := by
  simp [automatic]

/-- Every successful reservation has the path determined by its supplied identity,
regardless of the allocator's previous invocations. Repeating it fails.
Proof sketch: a successful reservation inserts its identity in the used
set and the next lookup finds that entry. -/
theorem supplied_spec {r t : RequestRoots} {s : RequestScope} {id : Nat}
    (h : r.supplied id = some (s, t)) :
    s.path = [1, id] ∧ t.supplied id = none := by
  unfold supplied at h
  split at h
  · contradiction
  · cases h
    simp [supplied, RequestMap.get_put]

/-- Every automatic invocation has a different path from every successfully
reserved logical invocation, even across interactions. -/
theorem automatic_ne_supplied (a : RequestRoots) {r t : RequestRoots}
    {s : RequestScope} {id : Nat} (h : r.supplied id = some (s, t)) :
    a.automatic.1.path ≠ s.path := by
  simp [automatic, (supplied_spec h).1]

end RequestRoots
namespace RequestScope

/-- For every allocation, the selected occurrence increases by one.
Every other occurrence is unchanged. Proof sketch: evaluate the map
lookup after insertion at the selected key. -/
theorem occurrence_allocate (s : RequestScope) (tag site i j : Nat) :
    (s.allocate tag site).2.occurrence i j =
      if (tag, site) = (i, j) then s.occurrence tag site + 1 else s.occurrence i j := by
  by_cases eq : tag = i
  · subst i; simp [allocate, occurrence, RequestMap.get_put]
  · simp [allocate, occurrence, RequestMap.get_put, eq]

/-- Two allocations give the same path exactly when their tags, sites,
occurrences and enclosing paths agree. Proof sketch: compare each
of the three prepended fields followed by the shared suffix. -/
theorem allocate_eq_iff (s t : RequestScope) (a i b j : Nat) :
    (s.allocate a i).1 = (t.allocate b j).1 ↔
      a = b ∧ i = j ∧ s.occurrence a i = t.occurrence b j ∧ s.path = t.path := by
  simp [allocate]

/-- After any sequence of allocations, the occurrence at every site is at
least its original value. Proof sketch: each update either increments
the counter or leaves it alone. Induct on the intervening allocations. -/
theorem occurrence_mono (s : RequestScope) (steps : List (Nat × Nat)) (tag site : Nat) :
    s.occurrence tag site ≤
      (steps.foldl (fun t p => (t.allocate p.1 p.2).2) s).occurrence tag site := by
  induction steps generalizing s with
  | nil => exact Nat.le_refl _
  | cons p _ ih =>
    apply Nat.le_trans _ (ih (s.allocate p.1 p.2).2)
    rw [occurrence_allocate]
    split
    · rename_i h
      cases h
      exact Nat.le_succ _
    · exact Nat.le_refl _

/-- After any intervening allocations, the next path differs from the original
one. Proof sketch: equal paths would require the original occurrence after its
increment. All intermediate steps preserve that lower bound. -/
theorem allocate_fresh (s : RequestScope) (a i b j : Nat) (steps : List (Nat × Nat)) :
    (s.allocate a i).1 ≠
      ((steps.foldl (fun t p => (t.allocate p.1 p.2).2) (s.allocate a i).2).allocate b j).1 := by
  intro h
  obtain ⟨rfl, rfl, heq, _⟩ := (allocate_eq_iff ..).mp h
  have bound := occurrence_mono (s.allocate a i).2 steps a i
  rw [← heq, occurrence_allocate, ite_eq_left rfl] at bound
  exact Nat.not_succ_le_self _ bound

/-- Two consecutive fresh questions have distinct identities regardless of
their answer types, sites and kinds. -/
theorem fresh_ne {Kind : Type → Type 1} {α β : Type} (s : RequestScope)
    (i j : Nat) (x : Kind α) (y : Kind β) :
    (s.fresh i x).1.id ≠ ((s.fresh i x).2.fresh j y).1.id :=
  fun h => allocate_fresh s 0 i 0 j [] (congrArg RequestId.path h)

/-- Every request path differs from every child scope path. -/
theorem fresh_ne_child {Kind : Type → Type 1} {α : Type} (s t : RequestScope)
    (i k j : Nat) (x : Kind α) :
    (s.fresh i x).1.id.path ≠ (t.child k j).1.path := by
  simp [fresh, child, allocate]

/-- Two consecutive nested computations have distinct scope paths. -/
theorem child_fresh (s : RequestScope) (a i b j : Nat) :
    (s.child a i).1.path ≠ ((s.child a i).2.child b j).1.path :=
  allocate_fresh s (a + 1) i (b + 1) j []

end RequestScope
end Belay.Core.Effects

namespace Belay.Core.Effects.RequestScope

/-- At every direct site and scope, the fresh request retains the supplied
kind and takes the path allocated at that site with tag zero.
Proof sketch: project the question from the allocator's result. -/
theorem fresh_request {K : Type → Type 1} {A : Type} (s : RequestScope) (site : Nat) (k : K A) :
    (s.fresh site k).1 = ⟨⟨(s.allocate 0 site).1⟩, k⟩ := by rfl

end Belay.Core.Effects.RequestScope
