import BelayFoundations.Completion.Paths

set_option doc.verso true

/-! Finite branching for chains of pending states. Use a relation between
pending states so that a return, a deadlock, or a gap can end the chain. -/
namespace BelayFoundations.Completion
variable {X : Type} {R : X → X → Prop} {x : X}

/-- The relation has finite branching if, for every state, there is a finite
list containing every successor of that state. The list may contain extra
states. For a deterministic step, a singleton list covers each successor.
An empty list covers a state with no successors. -/
def FiniteFan (R : X → X → Prop) : Prop :=
  ∀ x, ∃ xs : List X, ∀ y, R x y → y ∈ xs

/-- A state is bounded if there is a length such that no state is reachable
by exactly that many transitions from it. For example, a state with no
successors has a bound of one. -/
def Bounded (R : X → X → Prop) (x : X) := ∃ n, ∀ y, ¬ Reach R n x y

/-- If a final state is reachable in the longer length and the shorter length
is at most that length, some state is reachable in the shorter length.
Induct on the shorter length and keep the first transition from the
longer witness at each successor case. -/
theorem shorter (n m : Nat) (le : n ≤ m) {y : X} (h : Reach R m x y) :
    ∃ z, Reach R n x z := by
  induction n generalizing m x with
  | zero => exact ⟨x,rfl⟩
  | succ n ih =>
    cases m with
    | zero => omega
    | succ m =>
      obtain ⟨next,edge,path⟩ := h
      obtain ⟨z,hz⟩ := ih m (by omega) path
      exact ⟨z,next,edge,hz⟩

/-- Suppose every successor of the starting state is {name}`Bounded`. For any
finite list of states, there is one length such that every member of the
list that is a successor cannot reach any state at that length. The
condition imposes no bound on list members that are not successors.

Induct on the list. If the head is a successor, add its bound to the tail
bound and use {name}`shorter` to exclude any path of that combined length.
Otherwise, keep the tail bound. -/
theorem combine (xs : List X) (h : ∀ y, R x y → Bounded R y) :
    ∃ n, ∀ y, y ∈ xs → R x y → ∀ z, ¬ Reach R n y z := by
  induction xs with
  | nil => exact ⟨0, by simp⟩
  | cons y ys ih =>
    obtain ⟨n,hn⟩ := ih
    by_cases edge : R x y
    · obtain ⟨m,hm⟩ := h y edge
      refine ⟨n+m, ?_⟩
      intro a mem ok b path
      rcases List.mem_cons.mp mem with rfl | rest
      · obtain ⟨c,hc⟩ := shorter m _ (by omega) path
        exact hm c hc
      · obtain ⟨c,hc⟩ := shorter n _ (by omega) path
        exact hn a rest ok c hc
    · refine ⟨n, ?_⟩
      intro a mem ok
      rcases List.mem_cons.mp mem with rfl | rest
      · exact False.elim (edge ok)
      · exact hn a rest ok

/-- If the relation has {name}`FiniteFan` and the starting state is not
{name}`Bounded`, it has a successor that is also not bounded.

If every successor had a bound, {name}`combine` would give a single bound
for the finite cover. Adding one would bound the starting state. -/
theorem successor (fan : FiniteFan R) (big : ¬ Bounded R x) :
    ∃ y, R x y ∧ ¬ Bounded R y := by
  apply Classical.byContradiction
  intro small
  have h : ∀ y, R x y → Bounded R y :=
    fun y xy => Classical.byContradiction fun inf => small ⟨y,xy,inf⟩
  obtain ⟨xs,cover⟩ := fan x
  obtain ⟨n,all⟩ := combine xs h
  apply big
  refine ⟨n+1,?_⟩
  rintro z ⟨y,xy,rest⟩
  exact all y (cover y xy) xy z rest

/-- If the relation has {name}`FiniteFan`, the starting state is not
{name}`Bounded` if and only if some {name}`Path` starts there. Any additional
requirement on the complete path needs a separate proof.

Use {name}`successor` and classical choice to iterate through unbounded
states. Conversely, {name}`Path.reach` yields a witness for every length
and thus excludes a bound. -/
theorem konig (fan : FiniteFan R) :
    (¬ Bounded R x) ↔ ∃ p, Path R x p := by
  constructor
  · intro big
    let U := {a : X // ¬ Bounded R a}
    let f : U → U := fun a =>
      ⟨Classical.choose (successor fan a.property),
        (Classical.choose_spec (successor fan a.property)).2⟩
    let t := unfold f ⟨x,big⟩
    exact ⟨fun i => (t i).val, rfl,
      fun i => (Classical.choose_spec (successor fan (t i).property)).1⟩
  · rintro ⟨p,h⟩ ⟨n,blocked⟩
    exact blocked _ (h.reach n)

end BelayFoundations.Completion
