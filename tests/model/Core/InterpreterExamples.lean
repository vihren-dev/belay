import Belay.Core.Effects
import Belay.Sqlite.Model

set_option doc.verso true

/-! Compare Inputs.concrete, Inputs.relational, Residual.symbolic and
Decoder.finish in Belay.Core.Effects. A stored plan choice survives as an observation of a rolled-back
write. A later plan selection at the same site depends on that observation. -/

namespace InterpreterExamples
open Belay Belay.Core.Effects Belay.Sqlite.Model

/-- Run a speculative write and retain the observed values. -/
inductive Scope : Type → Type → Type 1 where
  /-- Discard the state written by the body. -/
  | rollback {X} : Scope X X

/-- Restore only the database. Leave the answer and any tape effects intact. -/
def scopes {M : Type → Type} [Monad M] : Scopes Scope (Machine M Nat Unit RequestId)
  | _, _, .rollback, body => fun saved => do
    match ← body saved with
    | .ret value _ => return .ret value saved
    | .unsupported reason => return .unsupported reason
    | .diverged => return .diverged

/-- An operation with one modeled cell, no modeled failure detail and identified gaps. -/
abbrev Example := Program (Operations SqliteRequest Nat Unit RequestId) Scope

/-- Allocate the first selection from two alternatives. -/
def first := RequestRoots.empty.automatic.1.fresh 5 (SqliteRequest.select 2 (by decide))

/-- The selected index determines how many alternatives are available next. -/
def later (n : Nat) := (first.2.fresh 5 (SqliteRequest.select (n + 1) (Nat.zero_lt_succ n))).1

/-- Store the first answer and read it back without asking again. -/
def save : Example (Nat × Nat) := do
  let chosen ← first.1.ask
  let _ ← Program.call (.right (.write chosen.val)) .ret
  let stored ← Program.call (.right .read) .ret
  return (chosen.val, stored)

/-- After rollback, issue a fresh request while the original observation is still known. -/
def program : Example (Nat × Nat × Nat) :=
  .scoped .rollback save fun (chosen, stored) => do
    let fresh ← (later stored).ask
    return (chosen, stored, fresh.val)

/-- Leave all external readings absent. This program needs none. -/
def inputs : Inputs SqliteRequest.semantics RequestId := ⟨fun _ => none, id⟩

/-- The concrete handler uses the SQLite default only for engine requests. -/
def pick : Policy SqliteRequest.semantics := fun q engine =>
  let known := q.kind.sample_isSome_iff.mpr engine
  ⟨q.kind.sample.get known, q.kind.sample_sound (Option.some_get known).symm⟩

/-- Keep each question as a predicate until the continuation uses an answer. -/
def residual : Residual SqliteRequest.semantics ND :=
  ⟨fun q => q.kind.permits, id, fun _ _ => rfl⟩

/-- Accept only selections in the current request's finite domain. -/
def index : {X : Type} → SqliteRequest X → Nat → Option X
  | _, .select n _, i => if h : i < n then some ⟨i, h⟩ else none
  | _, .clock, _ | _, .randomBytes _, _ | _, .permutation _, _ => none

/-- These fixed alternatives have stable indices. Reject all other evidence. -/
def decoder : Decoder inputs Nat where
  decode q i := index q.kind i
  valid := by
    rintro _ ⟨_, k⟩ i x h
    cases k <;> simp [index, SqliteRequest.semantics, SqliteRequest.permits] at *
  agrees := by
    rintro _ ⟨_, k⟩ i x h external
    cases k <;> simp [index, SqliteRequest.semantics, SqliteRequest.origin] at *

/-- Replay an exact tape from initial cell 7. -/
def run := Decoder.finish (program.fold (decoder.handler scopes)) 7

/-- Evidence uses the same site, but distinct occurrences. -/
def tape (a b : Nat) : Tape Nat := [(first.1.id, a), ((later a).id, b)]

#guard (program.fold (inputs.concrete pick scopes) 7) matches .ret (.ok (0, 0, 0)) 7
#guard run (tape 0 0) matches .ok (.ret (.ok (0, 0, 0)) 7)
#guard run (tape 1 0) matches .ok (.ret (.ok (1, 1, 0)) 7)
#guard run (tape 1 1) matches .ok (.ret (.ok (1, 1, 1)) 7)
#guard run (tape 0 1) matches .error (.invalid _)
#guard run [(first.1.id, 1), (first.1.id, 0)] matches .error (.mismatch ..)
#guard run [(first.1.id, 1)] matches .error (.missing _)
#guard run (tape 0 0 ++ tape 1 1) matches .error (.unexpected _)

/-- The concrete execution belongs to the reference relation. Proof sketch:
the scope maps the same witnessed body result to the same restored state. -/
example : (program.fold (inputs.relational scopes) 7) (program.fold (inputs.concrete pick scopes) 7) := by
  refine inputs.concrete_allows pick scopes scopes ?_ program 7
  intro X Y tag a b h saved
  cases tag
  simp only [scopes, bind, pure]
  refine ⟨_, h saved, ?_⟩
  cases a saved <;> rfl

/-- The symbolic fold preserves every result and final state. -/
example : program.fold (residual.symbolic inputs scopes) = program.fold (inputs.relational scopes) :=
  residual.symbolic_exact inputs scopes program

/-- For every outcome, the stored value is precisely the first choice
and the fresh selection belongs to the domain that choice determines.
Proof sketch: unfold both calls and simplify the finite domains.
Exactly three triples remain, each paired with the original state. -/
example (out : Result Nat Unit RequestId (Nat × Nat × Nat)) :
    program.fold (inputs.relational scopes) 7 out ↔
      ∃ (x : Fin 2) (y : Fin (x.val + 1)), out = .ret (.ok (x.val, x.val, y.val)) 7 := by
  simp [program, save, Program.fold, scopes, first, later, Request.ask, Program.bind,
    Inputs.relational, Inputs.interpret, SqliteRequest.semantics, SqliteRequest.permits, SqliteRequest.origin,
    Basic.handle, Machine.resume, bind, pure, Functor.map, RequestScope.fresh, Function.comp, or_and_right, exists_or]

end InterpreterExamples
