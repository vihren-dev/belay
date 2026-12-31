import BelayFoundations.Completion.Finite

set_option doc.verso true

/-! Admission of locally legal paths by a global property, followed by
projection to terminal observations. -/
namespace BelayFoundations.Completion
open BelayFoundations.Exec
variable {I J : Interface} {A S : Type}

/-- A sequence is admitted exactly when both conditions hold.

- It is a {name}`Path` from the given initial state.
- It satisfies the supplied property on the complete sequence.

Use {lean}`fun (_ : Nat → Nat) => True` for sequences of natural numbers
when local transitions are the only requirement. -/
def Admitted {X : Type} (R : X → X → Prop) (x : X) (allow : (Nat → X) → Prop)
    (p : Nat → X) : Prop := Path R x p ∧ allow p

/-- An outcome is possible if some sequence satisfies the given run predicate
and has the outcome's {name}`stop` frame at some index. This can describe
either a return or a model gap, according to the supplied outcome. -/
def Outcome (runs : (Nat → Frame A S) → Prop) (a : End A) : Prop :=
  ∃ p, runs p ∧ ∃ n, p n = stop a

/-- A run predicate guarantees return if both conditions hold.

- At least one sequence satisfies the predicate.
- For every such sequence, there is some index and some return value whose
  {name}`stop` frame occurs at that index.

A sequence that reaches only a gap supplies no return witness. -/
def MustReturn (runs : (Nat → Frame A S) → Prop) : Prop :=
  (∃ p, runs p) ∧ ∀ p, runs p → ∃ n a, p n = stop (.value a)

variable (r : (q : I.Q) → Spec J (I.A q)) (u : World J)

/-- Fix a step, an initial checkpoint and a terminal outcome. Suppose the
global property accepts every local path from that checkpoint that visits
the outcome's terminal frame at any index. Then the outcome is possible
under {name}`Admitted` if and only if some finite slice admits that frame.

Use {name}`terminal_iff` in both directions. Use the acceptance hypothesis
to admit the path obtained from a finite slice. For admission without an
additional requirement, use the property that is always true. -/
theorem project (step : Slice.Step I S A) (s : S) (a : End A)
    (allow : (Nat → Frame A S) → Prop)
    (accept : ∀ p, Path (edge r step u) (.value (.inr s)) p →
      ∀ n, p n = stop a → allow p) :
    Outcome (Admitted (edge r step u) (.value (.inr s)) allow) a ↔
      ∃ n, denote r (Slice.take step n s) u (stop a) := by
  constructor
  · rintro ⟨p,⟨localPath,_⟩,n,eq⟩
    exact ⟨n,(terminal_iff r step u n s a).mpr ⟨p,localPath,eq⟩⟩
  · rintro ⟨n,h⟩
    obtain ⟨p,hp,e⟩ := (terminal_iff r step u n s a).mp h
    exact ⟨p,⟨hp,accept p hp n e⟩,n,e⟩

/-- For any finite program and terminal outcome, that outcome is possible
along a local path of the exposed program if and only if {name}`denote`
admits the outcome for the original program in the given world.

Apply {name}`project` with the property that is always true, then use
{name}`relational_iff` to remove the slice budget. -/
theorem round_trip (p : Program I A) (a : End A) :
    Outcome (Admitted (edge r expose u) (.value (.inr p)) (fun _ => True)) a ↔
      denote r p u a := by
  exact (project r u expose p a _ (fun _ _ _ _ => trivial)).trans (relational_iff r u p a)

/-- For every finite program and every {name}`Path` from its initial
{name}`expose` checkpoint, there is an index and an outcome whose terminal
frame occurs at that index. The outcome can be a return or a gap. The
theorem assumes that a path exists.

Induct on the program and inspect the first transition. A return or a gap
ends the run at once. If a question has an admitted reply, apply induction
to the path tail and the continuation for that reply. -/
theorem finite_stops (p : Program I A) (t : Nat → Frame A (Program I A))
    (h : Path (edge r expose u) (.value (.inr p)) t) :
    ∃ n a, t n = stop a := by
  induction p generalizing t with
  | ret a =>
    have e := h.2 0
    rw [h.1] at e
    exact ⟨1,.value a, Eq.symm (show stop (.value a) = t 1 from e)⟩
  | gap tag =>
    have e := h.2 0
    rw [h.1] at e
    exact ⟨1,.gap tag, Eq.symm (show stop (.gap tag) = t 1 from e)⟩
  | ask q k ih =>
    have e := h.2 0
    rw [h.1] at e
    change Spec.bind (r q) (fun b => Spec.lift (.ret (.inr (k b)))) u (t 1) at e
    obtain ⟨x,_,e⟩ := e
    cases x with
    | gap tag => exact ⟨1,.gap tag, Eq.symm (show stop (.gap tag) = t 1 from e)⟩
    | value b =>
      have next : t 1 = .value (.inr (k b)) :=
        Eq.symm (show End.value (Sum.inr (k b)) = t 1 from e)
      obtain ⟨n,a,hend⟩ := ih b (fun i => t (i+1)) ⟨next,fun i => h.2 (i+1)⟩
      exact ⟨n+1,a,hend⟩

end BelayFoundations.Completion
