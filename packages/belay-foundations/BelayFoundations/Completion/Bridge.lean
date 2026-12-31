import BelayFoundations.Completion.Paths
import BelayFoundations.Interpret

set_option doc.verso true

/-! Relational transitions for a resumable program. Each step uses the same
question rules and the same public world. A result or a gap persists at all
later indices. -/
namespace BelayFoundations.Completion
open BelayFoundations.Exec
variable {I J : Interface} {A B S : Type}

/-- Interpret a program with one specification per typed question. The rule
supplies the allowed replies and gaps in each public world. For example, a
rule can use {name}`Spec.lift` to supply a determined reply. -/
def denote (r : (q : I.Q) → Spec J (I.A q)) (p : Program I A) : Spec J A :=
  interpret (rules (O := I) r) p

variable (r : (q : I.Q) → Spec J (I.A q))

/-- For any program and continuation, interpreting their {name}`Program.bind`
equals sequencing their interpretations with {name}`Spec.bind`. Thus the
two specifications admit the same endpoints in every world.

Apply {name}`interpret_bind`. Expanding the relational bind shows that
a gap bypasses any continuation. -/
theorem denote_bind (p : Program I A) (k : A → Program I B) :
    denote r (p.bind k) = Spec.bind (denote r p) (fun a => denote r (k a)) := by
  apply interpret_bind (rules (O := I) r)
  intro X Y why f
  change Spec.bind (Spec.lift (.gap why)) f = Spec.lift (.gap why)
  funext w o
  simp [Spec.bind, Spec.lift, run]

/-- An observation at a step boundary. A left value is a returned result, a
right value is a checkpoint, and a gap records why execution stopped. Use
{lean}`Unit` as the result type when a return has no payload. -/
abbrev Frame (A S : Type) := End (A ⊕ S)

/-- Decide whether a pair of boundary observations can be consecutive.

- From a checkpoint, the supplied relation must allow the next observation.
- From a return, the next observation must be the same return.
- From a gap, the next observation must be the same gap.

For a checkpoint with no possible next observation, use the relation that
is always false at that checkpoint. -/
def Next (rel : S → Frame A S → Prop) : Frame A S → Frame A S → Prop
  | .value (.inr s), y => rel s y
  | .value (.inl a), y => .value (.inl a) = y
  | .gap why, y => .gap why = y

/-- Embed a terminal outcome in a {name}`Frame`. A value becomes a left value
and a gap keeps its reason. For example, {name}`End.value` with a unit
payload becomes a terminal frame with a unit result. -/
def stop : End A → Frame A S
  | .value a => .value (.inl a)
  | .gap why => .gap why

/-- Derive the transition relation from a finite program for each checkpoint.
For a checkpoint, the next observation must be allowed by the step's
{name}`denote` specification at the given world. For a return or gap, the
next observation must equal the current observation, as in {name}`Next`. -/
def edge (step : Slice.Step I S A) (u : World J) : Frame A S → Frame A S → Prop :=
  Next fun s => denote r (step s) u

/-- For any terminal outcome, the relation {name}`Next` allows the transition
from its {name}`stop` frame to another frame if and only if the frames are
equal. Both the return case and the gap case reduce to equality. -/
theorem absorbing (rel : S → Frame A S → Prop) (a : End A) (z : Frame A S) :
    Next rel (stop a) z ↔ stop a = z := by cases a <;> rfl

variable (step : Slice.Step I S A) (u : World J)

/-- For any step budget and starting state, {name}`denote` admits a frame for
{name}`Slice.take` if and only if that frame is reachable from the starting
checkpoint in exactly that many {name}`edge` transitions.

Induct on the budget and use {name}`denote_bind` to expose the first step.
Use the induction hypothesis after a checkpoint. After a return or a gap,
use {name}`absorbing` to repeat the terminal frame for the remaining steps. -/
theorem slice_iff (n : Nat) (s : S) (y : Frame A S) :
    denote r (Slice.take step n s) u y ↔
      Reach (edge r step u) n (.value (.inr s)) y := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    rw [Slice.take, denote_bind, Reach]
    apply exists_congr
    intro x
    apply and_congr_right
    intro _
    have pad (m : Nat) (a : End A) :
        Reach (edge r step u) m (stop a) y ↔ stop a = y := by
      induction m with
      | zero => rfl
      | succ m hm =>
        rw [Reach]
        change (∃ z, Next _ (stop a) z ∧ _) ↔ _
        simp only [absorbing]
        constructor
        · rintro ⟨_,rfl,h⟩
          exact hm.mp h
        · exact fun h => ⟨_,rfl,hm.mpr h⟩
    cases x with
    | gap why => exact (pad n (.gap why)).symm
    | value v =>
      cases v with
      | inl a => exact (pad n (.value a)).symm
      | inr t => exact ih t

/-- For any budget, starting state and terminal outcome, the slice admits that
outcome's {name}`stop` frame if and only if there is a {name}`Path` from the
starting checkpoint that visits the frame at the budget index.

Apply {name}`slice_iff`. Extend finite reachability with a constant tail at
the terminal frame. In the other direction, take the finite path prefix. -/
theorem terminal_iff (n : Nat) (s : S) (a : End A) :
    denote r (Slice.take step n s) u (stop a) ↔
      ∃ p, Path (edge r step u) (.value (.inr s)) p ∧ p n = stop a := by
  rw [slice_iff]
  constructor
  · intro h
    apply extend_tail n h
    exact ⟨fun _ => stop a,rfl,fun _ => (absorbing _ a _).mpr rfl⟩
  · rintro ⟨p,h,eq⟩
    rw [← eq]
    exact h.reach n

/-- Suppose the step interpretation admits at least one frame from every
checkpoint in the given world. For any budget, starting state and frame,
the slice admits the frame if and only if a {name}`Path` from the starting
checkpoint visits it at the budget index.

Apply {name}`slice_iff` and {name}`reachable_iff`. The hypothesis gives a
successor for every checkpoint, and terminal frames are their own successors.
Use {name}`terminal_iff` if you only need terminal frames. -/
theorem slice_path (total : ∀ s, ∃ y, denote r (step s) u y)
    (n : Nat) (s : S) (y : Frame A S) :
    denote r (Slice.take step n s) u y ↔
      ∃ p, Path (edge r step u) (.value (.inr s)) p ∧ p n = y := by
  rw [slice_iff]
  apply reachable_iff
  rintro (_|why)
  · rename_i v
    cases v with
    | inl a => exact ⟨_,rfl⟩
    | inr t => exact total t
  · exact ⟨_,rfl⟩

end BelayFoundations.Completion
