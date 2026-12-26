import Belay.Core

set_option doc.verso true

/-! A host chooses a bit, saves it, then checks the saved bit.
A single success reply conceals two different states. -/

namespace CoreExamples
open Belay Belay.Core

/-- Two commands suffice to test sharing across a mutation and a read. -/
inductive Command : Type → Type 1 where
  /-- Pick a bit and store it as the state. -/
  | pick : Command Bool
  /-- Read the saved bit. -/
  | read : Command Bool

/-- Each trace records the request tag and the reply bit. -/
def step : {X : Type} → Bool → Command X → ND (Run Bool (Nat × Bool) Unit X)
  | _, _, .pick => fun r => ∃ x, r = ⟨[(0, x)], .ret x x⟩
  | _, s, .read => fun r => r = ⟨[(1, s)], .ret s s⟩

/-- Both requests always return. Picking false supplies one witness. -/
def spec : StepSpec Command Bool (Nat × Bool) Unit where
  step := step
  total s c := by
    cases c with
    | pick => exact ⟨_, false, rfl⟩
    | read => exact ⟨_, rfl⟩

/-- Compare the returned bit with a separate read of the state. -/
def check : Program Command Bool :=
  .ask .pick fun x => .ask .read fun y => .done (x == y)

/-- Every branch succeeds, and the two events agree with the final bit. -/
theorem correlated : Program.wp spec check (fun ok es t => ok = true ∧ es = [(0,t), (1,t)]) false := by
  simp [Program.wp, check, Program.pre, spec, step, Run.accepts]

/-- Every saved bit is possible, with the corresponding trace. -/
theorem possible (b : Bool) : Executes spec check false ⟨[(0,b), (1,b)], .ret true b⟩ := by
  have pick : spec.step false .pick ⟨[(0,b)], .ret b b⟩ := ⟨_, rfl⟩
  have read : spec.step b .read ⟨[(1,b)], .ret b b⟩ := rfl
  have done : Executes spec (.done (b == b)) b ⟨[], .ret true b⟩ := by simp
  exact Executes.returned (next := fun x => .ask .read fun y => .done (x == y)) pick
    (Executes.returned (next := fun y => .done (b == y)) read done)

/-- The successful answer is certain. -/
example : ND.Certain (Program.answers spec check false) := by
  apply (ND.certain_iff _).mpr
  refine ⟨true, ⟨_, _, _, possible true, rfl⟩, ?_⟩
  rintro a ⟨_, es, t, run, rfl⟩
  exact (show a = true ∧ es = _ from Program.pre_iff.mp correlated _ run).1

/-- Neither bit alone describes all successors. -/
example : ¬ ND.Certain (Program.successors spec check false) := by
  intro h
  obtain ⟨x, _, same⟩ := (ND.certain_iff _).mp h
  have forced (b : Bool) : b = x := same b ⟨_, _, _, possible b, rfl⟩
  exact Bool.false_ne_true ((forced false).trans (forced true).symm)

/-- Always emit a request and then stop according to the test flag. -/
def stop (gap : Bool) : {X : Type} → Bool → Command X → Run Bool Nat Unit X :=
  fun _ _ => ⟨[7], if gap then .unsupported () else .diverged⟩

/-- A divergent step preserves its prefix. -/
example : Executes (.lift (stop false)) check false ⟨[7], .diverged⟩ := .diverged rfl

/-- A deterministic divergence satisfies a liberal requirement. -/
example : Program.wlp (.lift (stop false)) check (fun _ _ _ => False) false := by
  simp [Program.wlp, check, stop, Run.accepts]

/-- Divergence violates total correctness even with a trivial postcondition. -/
example : ¬ Program.wp (.lift (stop false)) check (fun _ _ _ => True) false := by
  simp [Program.wp, check, stop, Run.accepts]

/-- An unsupported request fails under either policy. -/
example (allow : Bool) : ¬ Program.pre (.lift (stop true)) allow check (fun _ _ _ => True) false := by
  simp [check, stop, Run.accepts]

/-- A deterministic responder chooses false and echoes the state on read. -/
def fixed : {X : Type} → Bool → Command X → Run Bool Nat Unit X
  | _, _, .pick => ⟨[0], .ret false false⟩
  | _, s, .read => ⟨[1], .ret s s⟩

/-- Simplification alone establishes the complete deterministic result. -/
example : Program.wp (.lift fixed) check (fun ok es s => ok ∧ es = [0,1] ∧ s = false) true := by
  simp [Program.wp, check, fixed, Run.accepts, Program.pre]

end CoreExamples
