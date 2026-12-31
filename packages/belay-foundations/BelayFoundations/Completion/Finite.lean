import BelayFoundations.Completion.Bridge

set_option doc.verso true

/-! Fixed-world execution across step boundaries and the embedding of a
well-founded program as a resumable step. -/
namespace BelayFoundations.Completion
open BelayFoundations.Exec
variable {I J : Interface} {A S : Type}

/-- Run {name}`Slice.take` at the given depth in a fixed world. At depth zero
the observation is the initial checkpoint. Use {name}`run` directly for a
single finite program. -/
def view (w : World I) (step : Slice.Step I S A) (s : S) (n : Nat) :=
  run w (Slice.take step n s)

/-- Advance one {name}`Frame` in a fixed world. Run the step program at a
checkpoint. For a terminal frame, keep the same return value or gap reason. -/
def advance (w : World I) (step : Slice.Step I S A) : Frame A S → Frame A S
  | .value (.inr s) => run w (step s)
  | .value (.inl a) => .value (.inl a)
  | .gap why => .gap why

/-- For every step and initial state, {name}`Slice.take` at budget one is the
original step program. Expand the slice and simplify the continuation to
a return, then apply {name}`Program.bind_ret`. -/
theorem one (step : Slice.Step I S A) (s : S) : Slice.take step 1 s = step s := by
  rw [Slice.take]
  apply Eq.trans _ (Program.bind_ret (step s))
  congr 1
  funext x
  cases x <;> rfl

/-- For every depth, {name}`view` at the next depth equals {name}`advance`
applied to the current view in the same world. Split off a final step using
{name}`Slice.split` and evaluate the bind. At a checkpoint, the final slice
has budget one, so {name}`one` identifies it with the original step. -/
theorem next_view (w : World I) (step : Slice.Step I S A) (s : S) (n : Nat) :
    view w step s (n+1) = advance w step (view w step s n) := by
  unfold view
  rw [Slice.split, run_bind]
  cases run w (Slice.take step n s) with
  | gap _ => rfl
  | value v =>
    cases v with
    | inl _ => rfl
    | inr t => exact congrArg (run w) (one step t)

/-- A sequence is a {name}`Path` from the initial checkpoint under the relation
that sends each frame to its {name}`advance` frame if and only if it equals
{name}`view` at every index.

The initial observations agree. Induction on the index and {name}`next_view`
give equality at each successor. The same recurrence makes the executable
sequence a path. -/
theorem unique (w : World I) (step : Slice.Step I S A) (s : S) (p : Nat → Frame A S) :
    Path (fun x y => advance w step x = y) (.value (.inr s)) p ↔ p = view w step s := by
  constructor
  · intro h
    funext n
    induction n with
    | zero => exact h.1
    | succ n ih => rw [← h.2, ih, next_view]
  · rintro rfl
    exact ⟨rfl,fun i => (next_view w step s i).symm⟩

/-- If {name}`view` at a given depth is the {name}`stop` frame for an outcome,
then at every additional depth it is the same frame. Induct on the added
depth and apply {name}`next_view`. A return or gap stays fixed. -/
theorem stable {w : World I} {step : Slice.Step I S A} {s : S} {n : Nat} {a : End A}
    (h : view w step s n = stop a) (m : Nat) : view w step s (n+m) = stop a := by
  induction m with
  | zero => exact h
  | succ m ih => rw [← Nat.add_assoc, next_view, ih]; cases a <;> rfl

/-- Suppose that, for every question, the rule admits the answer from the
executable world as a value in the public world. Then for every step and
initial state, the complete sequence of executable observations is a
{name}`Path` through the relational transitions from the initial checkpoint.

Apply {name}`run_allowed` to the step program at each checkpoint and
{name}`next_view` to identify the resulting observation. Each terminal
observation remains fixed. The path may stay at checkpoints indefinitely. -/
theorem path_refines (r : (q : I.Q) → Spec J (I.A q)) (w : World I) (u : World J)
    (ok : ∀ q, r q u (.value (w q))) (step : Slice.Step I S A) (s : S) :
    Path (edge r step u) (.value (.inr s)) (view w step s) := by
  refine ⟨rfl, fun i => ?_⟩
  rw [next_view]
  cases view w step s i with
  | gap _ => rfl
  | value v =>
    cases v with
    | inl _ => rfl
    | inr t => exact run_allowed w u r ok (step t)

/-- Make the residual {name}`Program` a checkpoint. A return produces a left
value, a gap keeps its reason, and a question yields its selected continuation
as the next checkpoint. Use {name}`run` when checkpoints are unnecessary. -/
def expose : Slice.Step I (Program I A) A
  | .ret a => .ret (.inl a)
  | .gap why => .gap why
  | .ask q k => .ask q fun b => .ret (.inr (k b))

/-- For every world and program there is a depth at which {name}`view` with
{name}`expose` gives the {name}`stop` frame for its direct {name}`run`.
A return or gap needs one step. A question adds one step to the depth supplied
by induction for the continuation selected by the world. -/
theorem recovers (w : World I) (p : Program I A) :
    ∃ n, view w expose p n = stop (run w p) := by
  induction p with
  | ret a => exact ⟨1,rfl⟩
  | gap why => exact ⟨1,rfl⟩
  | ask q k ih =>
    obtain ⟨n,h⟩ := ih (w q)
    exact ⟨n+1,h⟩

/-- For every world, program and terminal outcome, some depth of {name}`view`
with {name}`expose` gives that outcome's terminal frame if and only if
the direct run yields that outcome.

Use {name}`recovers` for one direction. For the other, use {name}`stable` to
compare the two terminal observations at the sum of their depths, then
recover equality of the outcomes from equality of their frames. -/
theorem finite_iff (w : World I) (p : Program I A) (a : End A) :
    (∃ n, view w expose p n = stop a) ↔ run w p = a := by
  constructor
  · rintro ⟨n,h⟩
    obtain ⟨m,e⟩ := recovers w p
    have same := stable e n
    rw [Nat.add_comm,stable h] at same
    generalize run w p = b at same ⊢
    cases a <;> cases b <;> simp [stop] at same ⊢ <;> exact same.symm
  · rintro rfl
    exact recovers w p

/-- For every rule family, world, program and terminal outcome, the exposed
slice with zero budget rejects the outcome's {name}`stop` frame. That slice
admits only its initial checkpoint. -/
theorem zero_empty (r : (q : I.Q) → Spec J (I.A q)) (u : World J)
    (p : Program I A) (a : End A) :
    ¬ denote r (Slice.take expose 0 p) u (stop a) := by
  change ¬ End.value (Sum.inr p) = stop a
  cases a <;> simp [stop]

/-- For any rule family, world, program and terminal outcome, the original
program admits that outcome if and only if its {name}`expose` slice admits
the outcome's terminal frame at some budget.

Induct on the program. A return, a program gap, or a gap allowed by a
question rule can finish in one step. For an allowed reply the induction
hypothesis gives the correspondence for the remaining program. The
budget can depend on the witness for the admitted outcome. -/
theorem relational_iff (r : (q : I.Q) → Spec J (I.A q)) (u : World J)
    (p : Program I A) (a : End A) :
    (∃ n, denote r (Slice.take expose n p) u (stop a)) ↔ denote r p u a := by
  induction p with
  | ret x =>
    constructor
    · rintro ⟨_|n,h⟩
      · exact False.elim (zero_empty r u _ a h)
      · change End.value (Sum.inl x) = stop a at h
        change End.value x = a
        cases a <;> simp [stop] at h ⊢ <;> assumption
    · rintro (h : End.value x = a)
      subst a
      exact ⟨1,rfl⟩
  | gap tag =>
    constructor
    · rintro ⟨_|n,h⟩
      · exact False.elim (zero_empty r u _ a h)
      · change End.gap tag = stop a at h
        change End.gap tag = a
        cases a <;> simp [stop] at h ⊢ <;> assumption
    · rintro (h : End.gap tag = a)
      subst a
      exact ⟨1,rfl⟩
  | ask q k ih =>
    constructor
    · rintro ⟨_|n,h⟩
      · exact False.elim (zero_empty r u _ a h)
      · change Spec.bind (r q) (fun b => denote r (Slice.take expose n (k b))) u (stop a) at h
        obtain ⟨x,hx,h⟩ := h
        refine ⟨x,hx,?_⟩
        cases x with
        | value b => exact (ih b).mp ⟨n,h⟩
        | gap tag =>
          change End.gap tag = stop a at h
          change End.gap tag = a
          cases a <;> simp [stop] at h ⊢ <;> assumption
    · intro h
      change Spec.bind (r q) _ u a at h
      obtain ⟨x,hx,h⟩ := h
      cases x with
      | value b =>
        obtain ⟨n,hs⟩ := (ih b).mpr h
        exact ⟨n+1,_,hx,hs⟩
      | gap tag =>
        change End.gap tag = a at h
        subst a
        exact ⟨1,_,hx,rfl⟩

end BelayFoundations.Completion
