module

public import Belay.Core.Nondeterminism.Preconditions
public import Belay.Core.Nondeterminism.Laws

public section

set_option doc.verso true

/-! A reply can be unique even when the next state varies.
A singleton among returns also needs a return witness. -/

namespace Belay.Core.Program

variable {C : Type → Type 1} {S E G A B D : Type}

/-- Collect the observation of every returning run. Choose the projection
according to what the caller can see. -/
@[expose] def observe (spec : StepSpec C S E G) (p : Program C A) (s : S)
    (view : A → List E → S → B) : ND B :=
  fun b => ∃ a es t, Executes spec p s ⟨es, .ret a t⟩ ∧ b = view a es t

/-- All possible return values from the specified initial state. -/
@[expose] def answers (spec : StepSpec C S E G) (p : Program C A) (s : S) : ND A :=
  observe spec p s fun a _ _ => a

/-- All event lists of returning executions. Stopped prefixes remain in the run relation. -/
@[expose] def traces (spec : StepSpec C S E G) (p : Program C A) (s : S) : ND (List E) :=
  observe spec p s fun _ es _ => es

/-- All final states of the returning executions. -/
@[expose] def successors (spec : StepSpec C S E G) (p : Program C A) (s : S) : ND S :=
  observe spec p s fun _ _ t => t

/-- For any specification, program, starting state and view, there is a returning
execution and every returning execution yields the same view of value, trace and
successor. Unsupported and divergent executions impose no condition. -/
@[expose] def certain (spec : StepSpec C S E G) (p : Program C A) (s : S)
    (view : A → List E → S → B) : Prop := ND.Certain (observe spec p s view)

/-- All executions return and their observations form a singleton. -/
@[expose] def totalCertain (spec : StepSpec C S E G) (p : Program C A) (s : S)
    (view : A → List E → S → B) : Prop :=
  wp spec p (fun _ _ _ => True) s ∧ certain spec p s view

variable {spec : StepSpec C S E G} {p : Program C A} {s : S} {view : A → List E → S → B}

/-- Any function of a certain observation remains certain.
Proof sketch: project the witness and use agreement on the original observation. -/
theorem certain_map (h : certain spec p s view) (f : B → D) :
    certain spec p s (fun a es t => f (view a es t)) := by
  obtain ⟨_, ⟨a, es, t, run, rfl⟩, same⟩ := (ND.certain_iff _).mp h
  apply (ND.certain_iff _).mpr
  refine ⟨_, ⟨a, es, t, run, rfl⟩, ?_⟩
  rintro _ ⟨b, fs, u, other, rfl⟩
  exact congrArg f (same _ ⟨b, fs, u, other, rfl⟩)

/-- An unsupported or divergent run excludes total uniqueness.
Proof sketch: apply the total precondition to the stopped branch. -/
theorem stopped_not_totalCertain {es o} (run : Executes spec p s ⟨es, o⟩)
    (stopped : ∀ a t, o ≠ .ret a t) : ¬ totalCertain spec p s view := by
  intro h
  have ok := pre_iff.mp h.1 _ run
  cases o with
  | ret a t => exact stopped a t rfl
  | unsupported => exact ok
  | diverged => exact Bool.false_ne_true ok

end Belay.Core.Program
