import BelayFoundations.Slice

set_option doc.verso true

/-! Finite and complete paths through a transition relation. Each finite history
includes the initial state and one more state per transition. The caller supplies
the transitions, including any transition that repeats a terminal state. -/
namespace BelayFoundations.Completion
variable {X : Type} {R : X → X → Prop} {x y : X}

/-- At length zero, the initial and final states are equal. At a positive
length, some first successor is related to the initial state and can reach
the final state in the remaining number of transitions. Use length zero to
describe the history before any transition. -/
def Reach (R : X → X → Prop) : Nat → X → X → Prop
  | 0, a, b => a = b
  | d+1, a, b => ∃ c, R a c ∧ Reach R d c b

/-- A sequence is a path from the given state if both conditions hold.

- Its state at index zero is the given state.
- At each index, the relation allows the transition to the next state.

With an equality relation, a constant sequence at the given state is a path. -/
def Path (R : X → X → Prop) (x : X) (p : Nat → X) : Prop :=
  p 0 = x ∧ ∀ i, R (p i) (p (i+1))

/-- For every index of a {name}`Path`, the state at that index is reachable
by exactly that many transitions from the initial state.

Induct on the index. Use the first edge and apply the induction hypothesis
to the path that starts at index one. -/
theorem Path.reach {p : Nat → X} (h : Path R x p) (n : Nat) : Reach R n x (p n) := by
  induction n generalizing p x with
  | zero => exact h.1.symm
  | succ n ih =>
    refine ⟨p 1, h.1 ▸ h.2 0, ?_⟩
    exact ih (p := fun i => p (i+1)) ⟨rfl, fun i => h.2 (i+1)⟩

/-- If the relation allows an edge from the first state to the initial state
of a {name}`Path`, inserting the first state at index zero gives a path from
that state. The first edge uses the assumption. Each later edge comes from
the given path. -/
theorem prepend {p : Nat → X} (xy : R x y) (h : Path R y p) :
    Path R x (fun i => Nat.casesOn i x p) := by
  refine ⟨rfl, ?_⟩
  rintro (_|i)
  · change R x (p 0)
    rw [h.1]
    exact xy
  · exact h.2 i

/-- Iterate a next-state function. At index zero use the initial state. At
each later index apply the function to the previous state. For example, use
{lean}`Nat.succ` to enumerate natural numbers from a given starting number.
Use {lean}`(id : Nat → Nat)` to keep the state fixed. -/
def unfold (f : X → X) (x : X) : Nat → X
  | 0 => x
  | i+1 => f (unfold f x i)

/-- If a final state is reachable at the given length and some {name}`Path`
starts at that state, then there is a path from the initial state that
visits the final state at the given index.

Induct on the length and use {name}`prepend` to restore the first transition. -/
theorem extend_tail (n : Nat) (h : Reach R n x y)
    (tail : ∃ t, Path R y t) : ∃ p, Path R x p ∧ p n = y := by
  induction n generalizing x with
  | zero =>
    obtain ⟨t, ht⟩ := tail
    exact ⟨t, (show x = y from h).symm ▸ ht, ht.1⟩
  | succ n ih =>
    obtain ⟨_,edge,h'⟩ := h
    obtain ⟨t, ht, eq⟩ := ih h'
    exact ⟨_,prepend edge ht,eq⟩

/-- Suppose every state has some successor. Then a state is reachable at the
given length if and only if a {name}`Path` from the initial state visits it
at that index.

Choose a successor at each state and use {name}`unfold` to form a continuation.
Apply {name}`extend_tail` in one direction and {name}`Path.reach` in the
other. The chosen function is noncomputable. -/
theorem reachable_iff (total : ∀ a, ∃ b, R a b) (n : Nat) :
    Reach R n x y ↔ ∃ p, Path R x p ∧ p n = y := by
  constructor
  · intro h
    apply extend_tail n h
    let f := fun a => Classical.choose (total a)
    exact ⟨unfold f y, rfl, fun i => Classical.choose_spec (total (unfold f y i))⟩
  · rintro ⟨p,h,rfl⟩
    exact h.reach n

/-- For every index at most the given length, both sequences have the same
state at that index. At length zero this requires equality of the initial
states alone. -/
def Agree (n : Nat) (p q : Nat → X) := ∀ i, i ≤ n → p i = q i

/-- A family of finite histories, each given as a sequence indexed by state
number. The history at index n describes n transitions.

- Every history has the same initial state.
- In the history with n transitions, every transition from an index below
  n satisfies the relation.
- For every pair of history lengths, the shorter and longer histories agree
  through the shorter length.

The states after a history's last index are unrestricted. -/
structure Compatible (R : X → X → Prop) (x : X) (c : Nat → Nat → X) : Prop where
  /-- At every history length, the first state is the given initial state. -/
  start : ∀ n, c n 0 = x
  /-- For each history length and each index below that length, the relation
  allows the transition to the next state. Later transitions are unrestricted. -/
  legal : ∀ n i, i < n → R (c n i) (c n (i+1))
  /-- For any two history lengths with the first at most the second, both
  histories {name}`Agree` through the first length. -/
  restrict : ∀ n m, n ≤ m → Agree n (c n) (c m)

/-- For any {name}`Compatible` family of histories there is a sequence that
satisfies all three conditions.

- It is a {name}`Path` from the given state.
- It agrees with each history through the length of that history.
- Any sequence with those agreements equals it.

Read state i from the history of length i. Agreement with the history of
length i + 1 certifies the edge out of that state. Agreement at index i
of the history of length i also gives uniqueness. -/
theorem glue {c : Nat → Nat → X} (h : Compatible R x c) :
    ∃ p, Path R x p ∧ (∀ n, Agree n p (c n)) ∧
      ∀ q, (∀ n, Agree n q (c n)) → q = p := by
  refine ⟨fun i => c i i, ⟨h.start 0, ?_⟩, ?_, ?_⟩
  · intro i
    have e := h.restrict i (i+1) (by omega) i (Nat.le_refl i)
    simp only [e]
    exact h.legal (i+1) i (by omega)
  · intro n i hi
    exact h.restrict i n hi i (Nat.le_refl i)
  · intro q hq
    funext i
    exact hq i i (Nat.le_refl i)

/-- A property of sequences is closed if the following implication holds for
every sequence. If, for every length, some sequence satisfies the property
and {name}`Agree` holds with the original sequence through that length,
then the original sequence satisfies the property. Each length may have a different witness.

The property that accepts every sequence is closed. -/
def Closed (P : (Nat → X) → Prop) : Prop :=
  ∀ p, (∀ n, ∃ q, P q ∧ Agree n p q) → P p

/-- A property is {name}`Closed` if and only if every sequence that fails the
property has some finite length such that every sequence that agrees through
that length also fails the property.

In the forward direction, without such a length each length has a witness
that satisfies the property. Closedness then contradicts failure. In the
reverse direction, a witness at the refuting length contradicts the refutation. -/
theorem closed_iff (P : (Nat → X) → Prop) :
    Closed P ↔ ∀ p, ¬ P p → ∃ n, ∀ q, Agree n p q → ¬ P q := by
  constructor
  · intro h p hp
    apply Classical.byContradiction
    intro no
    apply hp
    apply h
    intro n
    exact Classical.byContradiction fun miss => no ⟨n, fun q eq ok => miss ⟨q,ok,eq⟩⟩
  · intro h p all
    exact Classical.byContradiction fun bad => by
      obtain ⟨n,block⟩ := h p bad
      obtain ⟨q,ok,agree⟩ := all n
      exact block q agree ok

/-- For every relation and initial state, the property of being a {name}`Path`
from that state is {name}`Closed`.

A witness that agrees through index zero certifies the initial state. A
witness that agrees through index one past any given index certifies the
edge at that index. -/
theorem paths_closed (R : X → X → Prop) (x : X) : Closed (Path R x) := by
  intro p h
  constructor
  · obtain ⟨q,hq,e⟩ := h 0
    exact (e 0 (Nat.le_refl _)).trans hq.1
  · intro i
    obtain ⟨q,hq,e⟩ := h (i+1)
    rw [e i (by omega), e (i+1) (Nat.le_refl _)]
    exact hq.2 i

/-! For example, {lean}`unfold Nat.succ 0` yields a sequence starting at zero.
Use {name}`Path` with the relation {lean}`fun a b : Nat => Nat.succ a = b`
to describe its transitions. Use {name}`Reach` when you only need a finite endpoint. -/

end BelayFoundations.Completion
