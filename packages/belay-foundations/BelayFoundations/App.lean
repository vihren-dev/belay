import BelayFoundations.Core
import BelayFoundations.Choice

set_option doc.verso true

/-! Compose state changes, errors, transactions and requests in one handler.
A session threads the allocation supply across events, including failed ones. -/

namespace BelayFoundations
namespace Application
open Exec

/-- State S is transactional. The outer execution's identity supply survives rollback. -/
abbrev App (I : Interface) (S E : Type) := ExceptT E (StateT S (StateT Nat (Program I)))

variable {I : Interface} {S E A : Type}

/-- Expose each reply, application state and next identity to all existing interpreters. -/
def lower (p : App I S E A) (s : S) (next : Nat := 0) :
    Program I ((Except E A × S) × Nat) := (p.run.run s).run next

/-- Execute a program with no access to the caller's mutable state. -/
def force (p : Program I A) : App I S E A := monadLift p

/-- Allocate now. Construct the typed request from the reserved identity. -/
def reserve (request : Nat → Program I A) : App I S E (Program I A) :=
  ExceptT.mk fun s n => .ret ((.ok (request n), s), n + 1)

/-- Read a declared occurrence immediately. A closing clock read uses its
own stable slot even when the opening read is skipped. -/
def receive (id : InputId) (request : InputId → Program I A) : App I S E A :=
  force (request id)

/-- Freeze ordinary state at creation, leaving only world questions for later. -/
def snapshot (make : S → Nat → Program I A) : App I S E (Program I A) := do
  reserve (make (← get))

/-- Define the policy on a completed reply. Only an escaping error restores S. -/
def finish (initial : S) (out : (Except E A × S) × Nat) :=
  match out with
  | ((.ok a, s), n) => ((Except.ok a, s), n)
  | ((.error e, _), n) => ((Except.error e, initial), n)

/-- A lexical transaction can be nested and rethrows the original error. -/
def atomic (p : App I S E A) : App I S E A :=
  ExceptT.mk fun s n => (lower p s n).bind fun out => .ret (finish s out)

/-- For any command, state, supply and world, a lexical transaction applies
{name}`finish` to every completed reply and propagates every gap unchanged.
Apply the execution bind equation and inspect the inner result. -/
theorem atomic_run (p : App I S E A) (s : S) (n : Nat) (w : World I) :
    run w (lower (atomic p) s n) =
      match run w (lower p s n) with
      | .value out => .value (finish s out)
      | .gap why => .gap why := by
  change run w ((lower p s n).bind fun out => .ret (finish s out)) = _
  rw [run_bind]
  cases run w (lower p s n) <;> rfl

/-- For any command failing in a world, the transaction in that world
restores its initial state and keeps the same error and successor supply.
Specialize {name}`atomic_run` to the failure. -/
theorem rollback (p : App I S E A) (s s' : S) (n n' : Nat) (w : World I) (e : E)
    (h : run w (lower p s n) = .value ((.error e, s'), n')) :
    run w (lower (atomic p) s n) = .value ((.error e, s), n') := by
  rw [atomic_run, h]
  rfl

/-- For any command succeeding in a world, its transaction returns the
same value, final state and supply. Specialize {name}`atomic_run` to success. -/
theorem commit (p : App I S E A) (s s' : S) (n n' : Nat) (w : World I) (a : A)
    (h : run w (lower p s n) = .value ((.ok a, s'), n')) :
    run w (lower (atomic p) s n) = .value ((.ok a, s'), n') := by
  rw [atomic_run, h]
  rfl


/-- Name a typed request at the point where uncertainty is introduced. -/
def fresh (root kind domain : Nat) (request : Key → Program I A) :
    App I S E (Program I A) :=
  reserve fun index => request (LowLevel.key root index kind domain)

/-- Turn an observed command into a replay step carrying the advanced supply. -/
def event (p : App I S E A) (accept : Except E A → Bool) (state : S × Nat) :
    Program I (Option (S × Nat)) := do
  let ((reply,s),n) ← lower p state.1 state.2
  pure (if accept reply then some (s,n) else none)

/-- Public observations expose the successor on both forms of modeled reply. -/
inductive Reply (S E A : Type) where
  /-- A normal return, including the state and next identity. -/
  | success (value : A) (state : S) (next : Nat)
  /-- A modeled error retains both state components for handlers. -/
  | failure (error : E) (state : S) (next : Nat)
  /-- An unmodeled execution has no successor. -/
  | gap (why : String)
  deriving DecidableEq


/-- Translate the execution interface into named observations. -/
def describe : End ((Except E A × S) × Nat) → Reply S E A
  | .value ((.ok a, s), n) => .success a s n
  | .value ((.error e, s), n) => .failure e s n
  | .gap why => .gap why

/-- The observation of an application command under fixed inputs. -/
def observe (w : World I) (p : App I S E A) (s : S) (n : Nat) :=
  describe (run w (lower p s n))

end Application

open Exec Application

/-- An application checkpoint. For example, an unacknowledged write still
produces a successor in the same root. The root index prevents implicit
cross-session reuse. Start a new independent run with a different root. -/
structure Session (root : Nat) (S : Type) where
  private mk ::
  /-- The client's transactional state, such as a stock count. -/
  state : S
  private next : Nat
  private logicalEvent : Nat

namespace Session
variable {root other : Nat} {I : Interface} {S T E A : Type}

/-- Begin at the first event with no previous reservations. For an isolated
session with a balance of 100 use root zero and initial state 100. -/
def start (root : Nat) (initial : S) : Session root S := ⟨initial, 0, 0⟩

/-- The logical event about to run, including prior events whose replies were lost.
Use this number to start a fresh task namespace for the event. -/
def eventIndex (s : Session root S) : Nat := s.logicalEvent

/-- Pair independent checkpoints only after checking that their roots differ.
For instance, roots zero and one are separated by {lean}`Nat.zero_ne_one`. -/
def independent (left : Session root S) (right : Session other T) (_ : root ≠ other) :
    Session root S × Session other T := (left, right)

/-- An event handler with implicit session and occurrence allocation. Use
ordinary state and exception operations. For custom interpreters the explicit
{name}`Application.App` and {name}`LowLevel.key` expose manual allocation. -/
structure Command (I : Interface) (S E A : Type) where
  private mk ::
  private body : Nat → Nat → App I S E A

/-- Sequencing uses the same event throughout one handler. -/
instance : Monad (Command I S E) where
  pure a := ⟨fun _ _ => pure a⟩
  bind p k := ⟨fun r i => p.body r i >>= fun a => (k a).body r i⟩

/-- Ordinary state operations affect only the application state. -/
instance : MonadStateOf S (Command I S E) where
  get := ⟨fun _ _ => get⟩
  set s := ⟨fun _ _ => set s⟩
  modifyGet f := ⟨fun _ _ => modifyGet f⟩

/-- Caught errors keep the state and allocation position at the throw. -/
instance : MonadExceptOf E (Command I S E) where
  throw e := ⟨fun _ _ => throw e⟩
  tryCatch p h := ⟨fun r i => tryCatch (p.body r i) fun e => (h e).body r i⟩

/-- Restore application state on an escaping error. A refused transfer still
consumes the name of its approval decision. -/
def atomic (p : Command I S E A) : Command I S E A :=
  ⟨fun r i => Application.atomic (p.body r i)⟩

/-- Allocate a decision now and ask later. Use distinct kinds for distinct
question families and domain zero for a fixed answer domain. -/
def reserve (kind domain : Nat) (request : Key → Program I A) :
    Command I S E (Program I A) :=
  ⟨fun r _ => fresh r kind domain request⟩

/-- Save the current state along with a decision, for example to remember a
price before a later discount. Use {name}`reserve` for state-independent requests. -/
def snapshot (kind domain : Nat) (request : S → Key → Program I A) :
    Command I S E (Program I A) := do
  reserve kind domain (request (← get))

/-- Evaluate a saved decision. Forcing it twice in one world repeats its answer.
A saved program retains the allocating root even when deliberately passed
to another session. Allocate again there for an independent decision. -/
def force (saved : Program I A) : Command I S E A :=
  ⟨fun _ _ => Application.force saved⟩

/-- Read a logical input without allocating internal names. For an optional
opening read and a mandatory closing read use slots zero and one respectively. -/
def receive (kind slot domain : Nat) (request : InputId → Program I A) : Command I S E A :=
  ⟨fun r i => Application.receive (LowLevel.input r i kind slot domain) request⟩

/-- Execute one event, returning the successor even on a modeled error. Thread
that successor through the next call even if the caller lost the reply. -/
def lower (p : Command I S E A) (s : Session root S) :
    Program I (Except E A × Session root S) := do
  let ((answer, state), next) ←
    Application.lower (p.body root s.logicalEvent) s.state s.next
  pure (answer, ⟨state, next, s.logicalEvent + 1⟩)

/-- Inspect a session event in one world. For replay across many worlds,
retain the program from {name}`lower` instead. -/
def observe (w : World I) (p : Command I S E A) (s : Session root S) :=
  run w (lower p s)

end Session
end BelayFoundations
