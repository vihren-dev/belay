import Belay.Core

set_option doc.verso true

/-! Exercise StepSpec.Simulates.pre, Program.Refines, Program.Refines.transfer
and Program.Hoare.frame under projection and strict inclusion.
A concrete implementation always picks true and keeps an extra frame.
The abstract specification permits either bit. Both expose the same log. -/

namespace TransferExamples
open Belay Belay.Core

/-- A host chooses between reading the saved bit and stopping. -/
inductive Cmd : Type → Type 1 where
  /-- Pick and store a bit. -/
  | pick : Cmd Bool
  /-- Read the stored bit. -/
  | read : Cmd Bool
  /-- Stop with a diagnostic. -/
  | gap : Cmd Bool
  /-- Do not return. -/
  | loop : Cmd Bool

/-- The concrete step specification chooses true, reads the saved bit
and retains an extra natural number to test the frame rule. -/
def concrete : StepSpec Cmd (Bool × Nat) Bool String :=
  .lift fun s c => match c with
    | .pick => ⟨[true], .ret true (true, s.2)⟩
    | .read => ⟨[s.1], .ret s.1 s⟩
    | .gap => ⟨[false], .unsupported "unsupported"⟩
    | .loop => ⟨[], .diverged⟩

/-- The abstract step relation permits either bit at pick and preserves
its value on read. Its two outcomes test one-way guarantee transfer. -/
def step : {X : Type} → Bool → Cmd X → ND (Run Bool Bool Unit X)
  | _, _, .pick => fun r => ∃ a, r = ⟨[a], .ret a a⟩
  | _, s, .read => fun r => r = ⟨[s], .ret s s⟩
  | _, _, .gap => fun r => r = ⟨[false], .unsupported ()⟩
  | _, _, .loop => fun r => r = ⟨[], .diverged⟩

/-- The abstract specification forgets the frame. Choosing false proves
totality for pick and supplies a trace absent from the implementation. -/
def model : StepSpec Cmd Bool Bool Unit where
  step := step
  total s c := by
    cases c with
    | pick => exact ⟨_, false, rfl⟩
    | read | loop | gap => exact ⟨_, rfl⟩

/-- Check each command against {name}`StepSpec.Simulates`.
Proof sketch: match the chosen bit, forget the extra cell and preserve stops. -/
theorem sim : concrete.Simulates model (fun s t => s.1 = t) := by
  intro X s t cmd r init h
  subst t
  cases cmd <;> cases h
  · exact ⟨_, ⟨true, rfl⟩, .ret rfl⟩
  · exact ⟨_, rfl, .ret rfl⟩
  · exact ⟨_, rfl, .gap⟩
  · exact ⟨_, rfl, .diverged⟩

/-- The reply selects a different continuation on each branch. -/
def host : Program Cmd Bool :=
  .ask .pick fun b => if b then .ask .read .done else .done false

/-- Check {name}`StepSpec.Simulates.pre` on a postcondition using the final state. -/
example : Program.wp concrete host (fun b _ t => b = t.1) (false, 7) := by
  apply sim.pre (post := fun b _ t => b = t) (t := false) rfl
  · intro _ _ _ _ eq h
    exact h.trans eq.symm
  · rintro _ ⟨b, rfl⟩
    cases b
    · rfl
    · rintro _ rfl
      rfl

/-- Check that {name}`Program.Refines` is directional. The abstract
trace with a false choice has no concrete witness. -/
example : ¬ Program.Refines model concrete host host (fun t s => t = s.1)
    Run.events Run.events := by
  intro h
  have allowed : Executes model host false ⟨[false], .ret false false⟩ :=
    Executes.returned (spec := model) (s := false) (c := Cmd.pick)
      (next := fun b => if b then .ask .read .done else .done false)
      (r := ⟨[], .ret false false⟩) (es := [false]) (x := false)
      (t := false) ⟨false, rfl⟩ (.done ..)
  obtain ⟨u, hu, eq⟩ := h (t := (false, 7)) rfl allowed
  cases hu with
  | returned first _ => cases first; simp [Run.prepend] at eq
  | unsupported step | diverged step => cases step

/-- Check {name}`Program.Refines.transfer` even when the last command
stops. The trace retains the pick and the unsupported request. -/
example : ∀ r, Executes concrete (.ask .pick fun _ => .ask .gap .done) (false, 0) r →
    r.events.length = 2 := by
  have ref : Program.Refines concrete model (.ask .pick fun _ => .ask .gap .done)
      (.ask .pick fun _ => .ask .gap .done) (fun s t => s.1 = t) Run.events Run.events :=
    Program.refines_of_simulation sim (by intro r u h; cases h <;> rfl)
  apply ref.transfer (t := false) rfl (fun es => es.length = 2)
  intro u hu
  cases hu with
  | returned step rest =>
    obtain ⟨_, eq⟩ := step
    cases eq
    cases rest with
    | unsupported stop => cases stop; rfl
    | returned h _ | diverged h => cases h
  | unsupported h | diverged h => obtain ⟨_, h⟩ := h; cases h

/-- Check {name}`Program.Hoare.frame` on a pick followed by a read. -/
example : Program.Hoare concrete false (fun _ => True)
    ((.ask .pick .done : Program Cmd Bool).bind fun _ => .ask .read .done)
    (fun s _ _ t => t.2 = s.2) := by
  apply Program.Hoare.frame Prod.snd
  · rintro _ _ _ rfl
    rfl
  · rintro _ _ _ _ rfl
    rfl

end TransferExamples
