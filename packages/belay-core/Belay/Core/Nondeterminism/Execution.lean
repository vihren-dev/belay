module

public import Belay.Core.Nondeterminism.Results

public section

set_option doc.verso true

/-! A finite sequence of requests can branch on each concrete reply. Each
step records its own events even when the program cannot continue. -/

namespace Belay.Core

/-- A returned reply carries its successor. A gap or a divergent request stops the branch. -/
inductive Outcome (S G A : Type) where
  /-- The next request can depend on both this answer and its effects. -/
  | ret (answer : A) (state : S)
  /-- The model cannot describe this branch beyond the recorded prefix. -/
  | unsupported (reason : G)
  /-- The command does not return. -/
  | diverged

/-- The state and answer of a run stay paired with the events that led to them. -/
structure Run (S E G A : Type) where
  /-- The events in interaction order. -/
  events : List E
  /-- The return or the reason this branch stopped. -/
  outcome : Outcome S G A

/-- Each command selects its own reply type. Totality prevents an empty relation
from discarding a branch of a larger program. -/
structure StepSpec (C : Type → Type 1) (S E G : Type) where
  /-- The allowed records for one request from a given state. -/
  step : {X : Type} → S → C X → ND (Run S E G X)
  /-- Every request in every state has at least one record, possibly a gap. -/
  total : ∀ {X : Type} (s : S) (c : C X), ∃ r, step s c r

/-- The host can issue requests and choose the next program from each reply. -/
inductive Program (C : Type → Type 1) (A : Type) : Type 1 where
  /-- Finish with a value, without issuing another request. -/
  | done (a : A)
  /-- Issue one request and continue only if it returns. -/
  | ask {X : Type} (command : C X) (next : X → Program C A)

variable {C : Type → Type 1} {S E G A B X : Type}

/-- Lift a deterministic evaluator by permitting exactly its chosen record.
Use this when that record describes all allowed behavior. -/
@[expose] def StepSpec.lift (f : {X : Type} → S → C X → Run S E G X) : StepSpec C S E G where
  step s c r := r = f s c
  total _ _ := ⟨_, rfl⟩

/-- Prefix a trace without changing the branch outcome. -/
@[expose] def Run.prepend (es : List E) (r : Run S E G A) : Run S E G A :=
  { r with events := es ++ r.events }

/-- Sequence a host continuation at each return site. -/
@[expose] def Program.bind : Program C A → (A → Program C B) → Program C B
  | .done a, k => k a
  | .ask c next, k => .ask c fun x => (next x).bind k

/-- Write finite host programs in ordinary do notation. -/
instance : Monad (Program C) where
  pure := .done
  bind := Program.bind

/-- A run is permitted exactly when the steps can produce its trace and
outcome along one path. For example, a stopped step has no continuation. -/
inductive Executes (spec : StepSpec C S E G) : Program C A → S → Run S E G A → Prop where
  /-- A pure return emits no events and keeps the initial state. -/
  | done (a : A) (s : S) : Executes spec (.done a) s ⟨[], .ret a s⟩
  /-- A step and its matching continuation give a run with both traces in order. -/
  | returned {X : Type} {c : C X} {next : X → Program C A} {s es x t r} :
      spec.step s c ⟨es, .ret x t⟩ → Executes spec (next x) t r →
      Executes spec (.ask c next) s (r.prepend es)
  /-- A gap in one request ends that branch with its known events. -/
  | unsupported {X : Type} {c : C X} {next : X → Program C A} {s es g} :
      spec.step s c ⟨es, .unsupported g⟩ → Executes spec (.ask c next) s ⟨es, .unsupported g⟩
  /-- A divergent request ends this finite description with its known prefix. -/
  | diverged {X : Type} {c : C X} {next : X → Program C A} {s es} :
      spec.step s c ⟨es, .diverged⟩ → Executes spec (.ask c next) s ⟨es, .diverged⟩

end Belay.Core
