module

public import Belay.Core.Nondeterminism.ExecutionLaws
import all Belay.Core.Nondeterminism.Execution

public section

set_option doc.verso true

/-! Total and liberal preconditions differ only on divergence.
Neither lets a missing part of the model prove a guarantee. -/

namespace Belay.Core

variable {C : Type → Type 1} {S E G A B : Type}

/-- Check the postcondition on each return. A gap always fails. Divergence
satisfies the condition exactly when the caller allows it. -/
@[expose] def Run.accepts (allow : Bool) (q : A → List E → S → Prop) : Run S E G A → Prop
  | ⟨es, .ret a t⟩ => q a es t
  | ⟨_, .unsupported _⟩ => False
  | ⟨_, .diverged⟩ => allow = true

namespace Program

/-- For any specification, divergence policy, postcondition and starting state,
a completed program checks the postcondition on its value, empty trace and unchanged
state. For a request, every permitted record must pass {name}`Run.accepts`.
An unsupported record fails. Divergence succeeds exactly when allowed. Each return
requires the continuation on that reply to satisfy the recursive precondition from
its successor state, prepending that record's events to every continuation trace. -/
@[expose] def pre (spec : StepSpec C S E G) (allow : Bool) :
    Program C A → (A → List E → S → Prop) → S → Prop
  | .done a, q, s => q a [] s
  | .ask c k, q, s => ∀ r, spec.step s c r →
      r.accepts allow fun x es t => pre spec allow (k x) (fun a fs => q a (es ++ fs)) t

/-- Every execution must return and satisfy the postcondition. -/
@[expose] def wp (spec : StepSpec C S E G) (p : Program C A) := pre spec false p

/-- Divergence is allowed. Every other execution must return and satisfy the postcondition. -/
@[expose] def wlp (spec : StepSpec C S E G) (p : Program C A) := pre spec true p

variable {spec : StepSpec C S E G} {allow : Bool} {p : Program C A} {s : S}
  {q : A → List E → S → Prop}

/-- Prepending events is equivalent to prefixing the trace in the postcondition.
Proof sketch: only a return consults the postcondition. -/
theorem accepts_prepend (r : Run S E G A) (es : List E) :
    (r.prepend es).accepts allow q ↔ r.accepts allow (fun a fs => q a (es ++ fs)) := by
  obtain ⟨_, _ | _ | _⟩ := r <;> rfl

/-- For either termination policy, the recursive precondition holds exactly
when every run satisfies the corresponding outcome test.
Proof sketch: invert a request run in one direction. For the other, extend
each permitted first step with each run of its continuation. -/
theorem pre_iff : pre spec allow p q s ↔ ∀ r, Executes spec p s r → r.accepts allow q := by
  induction p generalizing q s with
  | done a => simp [pre, Run.accepts]
  | ask c k ih =>
    rw [pre]
    constructor
    · intro h r hr
      rcases Executes.ask_iff.mp hr with ⟨es, x, t, u, step, rest, rfl⟩ |
        ⟨es, g, step, rfl⟩ | ⟨es, step, rfl⟩
      · exact (accepts_prepend u es).mpr ((ih x).mp (h _ step) u rest)
      · exact (show False from h _ step).elim
      · exact h _ step
    · rintro h ⟨es, outcome⟩ step
      cases outcome with
      | ret x t =>
        apply (ih x).mpr
        intro u hu
        exact (accepts_prepend u es).mp (h _ (.returned step hu))
      | unsupported => exact h _ (.unsupported step)
      | diverged => exact h _ (.diverged step)

/-- A bound program meets a requirement exactly when its first part meets
the requirement of its continuation with the preceding events included.
Proof sketch: apply induction under each returning request and reassociate
event concatenation. Stopped requests ignore the continuation. -/
theorem pre_bind (k : A → Program C B) (post : B → List E → S → Prop) :
    pre spec allow (p.bind k) post s ↔
      pre spec allow p (fun a es t => pre spec allow (k a) (fun b fs => post b (es ++ fs)) t) s := by
  induction p generalizing s post with
  | done => simp [pre]
  | ask c next ih =>
    simp only [bind, pre]
    apply forall_congr'
    rintro ⟨es, o⟩
    cases o with
    | ret x t => simp only [Run.accepts, ih x, List.append_assoc]
    | unsupported | diverged => rfl

/-- Weakening a postcondition preserves the precondition under either policy.
Proof sketch: use the implication on each returning execution. -/
theorem consequence {q' : A → List E → S → Prop} (weaken : ∀ a es t, q a es t → q' a es t)
    (h : pre spec allow p q s) : pre spec allow p q' s := by
  apply pre_iff.mpr
  rintro ⟨es, o⟩ run
  have ok := pre_iff.mp h _ run
  cases o with
  | ret a t => exact weaken a es t ok
  | unsupported | diverged => exact ok

/-- For every evaluator, request, continuation, policy, postcondition and initial
state, {name}`pre` for the lifted request holds exactly when the evaluator's record
passes {name}`Run.accepts` under that policy. On return this checks {name}`pre` for
the continuation at its reply and successor state with its events prepended to
the trace presented to the postcondition.
Proof sketch: singleton membership forces the evaluator's result. -/
@[simp] theorem pre_lift {X : Type} (f : {X : Type} → S → C X → Run S E G X)
    (c : C X) (k : X → Program C A) :
    pre (.lift f) allow (.ask c k) q s ↔
      (f s c).accepts allow (fun x es t => pre (.lift f) allow (k x) (fun a fs => q a (es ++ fs)) t) := by
  simp only [pre, StepSpec.lift_iff, forall_eq]

end Program
end Belay.Core
