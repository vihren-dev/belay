module

public import Belay.Core.Nondeterminism.Execution
import all Belay.Core.Nondeterminism.Execution

public section

set_option doc.verso true

/-! Composition preserves the intermediate state and every event, including a stopped prefix. -/

namespace Belay.Core

variable {C : Type → Type 1} {S E G X A B D : Type} {spec : StepSpec C S E G}

/-- A lift permits exactly the given record for every input.
Proof sketch: the step relation of {name}`StepSpec.lift` is equality with the function result. -/
@[simp] theorem StepSpec.lift_iff (f : {X : Type} → S → C X → Run S E G X)
    (s : S) (c : C X) (r : Run S E G X) : (lift f).step s c r ↔ r = f s c := Iff.rfl

/-- Returning a value and then calling a continuation calls it on that value. -/
@[simp] theorem Program.done_bind (a : A) (k : A → Program C B) :
    (done a).bind k = k a := rfl

/-- Binding a return preserves any program.
Proof sketch: apply the same fact to every continuation of a request. -/
@[simp] theorem Program.bind_done (p : Program C A) : p.bind done = p := by
  induction p with
  | done => rfl
  | ask c k ih => simp [bind, ih]

/-- Regrouping two continuations preserves any program.
Proof sketch: induct on the first program and use the law for each reply. -/
theorem Program.bind_assoc (p : Program C A) (k : A → Program C B) (h : B → Program C D) :
    (p.bind k).bind h = p.bind fun a => (k a).bind h := by
  induction p with
  | done => rfl
  | ask c next ih => simp [bind, ih]

namespace Executes

/-- A pure program returns precisely the given value and state with no events.
Proof sketch: only the return constructor applies. -/
@[simp] theorem done_iff {a : A} {s : S} {r : Run S E G A} :
    Executes spec (.done a) s r ↔ r = ⟨[], .ret a s⟩ := by
  constructor
  · intro h; cases h; rfl
  · rintro rfl; exact .done a s

/-- A request either continues with its own reply and successor or stops with its own prefix.
Proof sketch: invert the three request constructors and reconstruct each one. -/
theorem ask_iff {c : C X} {k : X → Program C A} {s : S} {r : Run S E G A} :
    Executes spec (.ask c k) s r ↔
      (∃ es x t u, spec.step s c ⟨es, .ret x t⟩ ∧ Executes spec (k x) t u ∧ r = u.prepend es) ∨
      (∃ es g, spec.step s c ⟨es, .unsupported g⟩ ∧ r = ⟨es, .unsupported g⟩) ∨
      (∃ es, spec.step s c ⟨es, .diverged⟩ ∧ r = ⟨es, .diverged⟩) := by
  constructor
  · intro h
    cases h with
    | returned a b => exact .inl ⟨_, _, _, _, a, b, rfl⟩
    | unsupported a => exact .inr (.inl ⟨_, _, a, rfl⟩)
    | diverged a => exact .inr (.inr ⟨_, a, rfl⟩)
  · rintro (⟨_, _, _, _, a, b, rfl⟩ | ⟨_, _, a, rfl⟩ | ⟨_, a, rfl⟩)
    · exact .returned a b
    · exact .unsupported a
    · exact .diverged a

/-- Every program from every state has a run, including when a step stops.
Proof sketch: use totality of each request and induction at a returned reply. -/
theorem total (spec : StepSpec C S E G) (p : Program C A) (s : S) : ∃ r, Executes spec p s r := by
  induction p generalizing s with
  | done a => exact ⟨_, .done a s⟩
  | ask c k ih =>
    obtain ⟨⟨es, outcome⟩, h⟩ := spec.total s c
    cases outcome with
    | ret x t =>
      obtain ⟨_, hr⟩ := ih x t
      exact ⟨_, .returned h hr⟩
    | unsupported => exact ⟨_, .unsupported h⟩
    | diverged => exact ⟨_, .diverged h⟩

/-- Including each permitted step in another specification includes all program runs.
Proof sketch: map each step in the derivation, retaining the exact intermediate state. -/
theorem mono {other : StepSpec C S E G}
    (h : ∀ {X : Type} (s : S) (c : C X) r, spec.step s c r → other.step s c r)
    {p : Program C A} {s r} (run : Executes spec p s r) : Executes other p s r := by
  induction run with
  | done => exact .done _ _
  | returned a _ ih => exact .returned (h _ _ _ a) ih
  | unsupported a => exact .unsupported (h _ _ _ a)
  | diverged a => exact .diverged (h _ _ _ a)

/-- A bound program either returns from its first part and continues with the same
state, or stops in the first part. In both cases the trace includes all prior events.
Proof sketch: split each request at its outcome. Apply induction to the tail and
reassociate trace concatenation. In reverse, reconstruct the same first request. -/
theorem bind_iff {p : Program C A} {k : A → Program C B} {s : S} {r : Run S E G B} :
    Executes spec (p.bind k) s r ↔
      (∃ es a t u, Executes spec p s ⟨es, .ret a t⟩ ∧ Executes spec (k a) t u ∧ r = u.prepend es) ∨
      (∃ es g, Executes spec p s ⟨es, .unsupported g⟩ ∧ r = ⟨es, .unsupported g⟩) ∨
      (∃ es, Executes spec p s ⟨es, .diverged⟩ ∧ r = ⟨es, .diverged⟩) := by
  induction p generalizing s r with
  | done a =>
    simp [Run.prepend]
    constructor
    · exact fun h => ⟨[], a, s, ⟨rfl, rfl, rfl⟩, r, h, by simp⟩
    · rintro ⟨_, _, _, ⟨rfl, rfl, rfl⟩, u, h, rfl⟩
      simpa using h
  | ask c next ih =>
    rw [Program.bind, ask_iff]
    constructor
    · rintro (⟨es, x, t, u, step, rest, rfl⟩ | ⟨es, g, step, rfl⟩ | ⟨es, step, rfl⟩)
      · rcases (ih x).mp rest with ⟨fs, a, v, w, left, right, rfl⟩ | ⟨fs, g, left, rfl⟩ | ⟨fs, left, rfl⟩
        · exact .inl ⟨es ++ fs, a, v, w, .returned step left, right, by simp [Run.prepend]⟩
        · exact .inr (.inl ⟨_, g, .returned step left, rfl⟩)
        · exact .inr (.inr ⟨_, .returned step left, rfl⟩)
      · exact .inr (.inl ⟨_, g, .unsupported step, rfl⟩)
      · exact .inr (.inr ⟨_, .diverged step, rfl⟩)
    · rintro (⟨es, a, t, u, left, right, rfl⟩ | ⟨es, g, left, rfl⟩ | ⟨es, left, rfl⟩)
      · rcases ask_iff.mp left with ⟨fs, x, v, ⟨gs, o⟩, step, rest, eq⟩ | ⟨_, _, _, eq⟩ | ⟨_, _, eq⟩
        · cases eq
          exact .inl ⟨fs, x, v, u.prepend gs, step,
            (ih x).mpr (.inl ⟨gs, a, t, u, rest, right, rfl⟩), by simp [Run.prepend]⟩
        · cases eq
        · cases eq
      · rcases ask_iff.mp left with ⟨fs, x, v, ⟨gs, o⟩, step, rest, eq⟩ | ⟨_, _, step, eq⟩ | ⟨_, _, eq⟩
        · cases eq
          exact .inl ⟨fs, x, v, _, step, (ih x).mpr (.inr (.inl ⟨gs, g, rest, rfl⟩)), rfl⟩
        · cases eq; exact .inr (.inl ⟨_, _, step, rfl⟩)
        · cases eq
      · rcases ask_iff.mp left with ⟨fs, x, v, ⟨gs, o⟩, step, rest, eq⟩ | ⟨_, _, _, eq⟩ | ⟨_, step, eq⟩
        · cases eq
          exact .inl ⟨fs, x, v, _, step, (ih x).mpr (.inr (.inr ⟨gs, rest, rfl⟩)), rfl⟩
        · cases eq
        · cases eq; exact .inr (.inr ⟨_, step, rfl⟩)

end Executes
end Belay.Core
