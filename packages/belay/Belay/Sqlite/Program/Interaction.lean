import Belay.Sqlite.Program.Reply

set_option doc.verso true

/-! Each statement is one host request. A concrete reply and the successor
connection must be justified by the same execution of that statement. -/

namespace Belay.Sqlite.Interaction

open Belay.Sqlite.Model

/-- A host supplies the statement and all bound values together. -/
structure Request where
  /-- The syntax before resolution in the current connection. -/
  statement : Syntax.Statement
  /-- Parameters in binding order. -/
  values : List Value

/-- Requests are observable even when execution cannot produce a reply. -/
inductive Event where
  /-- Attempt the statement. -/
  | request (request : Request)
  /-- Deliver a concrete response to the host. -/
  | response (reply : Reply)

/-- Only statement commands are needed for a single connection. -/
inductive Command : Type → Type 1 where
  /-- The answer type prevents forwarding a raw descriptor. -/
  | issue (request : Request) : Command Reply

/-- State at the start of the next interaction. -/
structure State where
  /-- The clock shared across statement evaluations. -/
  clock : Option Clock
  /-- Index of the next statement in the clock schedule. -/
  index : Nat
  /-- Includes transaction state and connection counters. -/
  connection : Connection

/-- Advance once after any reply, including a modeled error. -/
def State.advance (s : State) (next : Connection) : State :=
  { s with index := s.index + 1, connection := next }

/-- A stopped branch retains the request. Its diagnostic text is available
from the evaluator separately and does not participate in trace equality. -/
def stopped (q : Request) : Belay.Core.Run State Event Unit Reply :=
  ⟨[.request q], .unsupported ()⟩

/-- A response records both events and returns the successor to the host. -/
def returned (q : Request) (reply : Reply) (s : State) : Belay.Core.Run State Event Unit Reply :=
  ⟨[.request q, .response reply], .ret reply s⟩

/-- For any context, state and request, an incomplete step admits the
stopped trace and any replies supported by {name}`partialExecutions`.
A continuing step admits exactly the records obtained by
choosing an execution and a reply it allows at the starting state, then
returning that reply with the chosen execution's successor. -/
def Admits (ctx : ResolveContext) (s : State) (q : Request) :
    Belay.ND (Belay.Core.Run State Event Unit Reply) := fun record =>
  match runScriptStep ctx s.clock s.index s.connection q.statement q.values with
  | .ended _ => record = stopped q ∨
    ∃ execution ∈ partialExecutions ctx s.clock s.index s.connection q.statement q.values, ∃ reply,
      Reply.Allowed (runScriptPermits ctx s.clock s.index s.connection q.statement q.values)
        execution.output reply ∧ record = returned q reply (s.advance execution.next)
  | .continued output next others =>
    ∃ execution ∈ (RunStep.continued output next others).executions, ∃ reply,
      Reply.Allowed (runScriptPermits ctx s.clock s.index s.connection q.statement q.values)
        execution.output reply ∧ record = returned q reply (s.advance execution.next)

/-- Execute one request using the model's first successor and its sampled
reply. A missing sample would stop the branch. {name}`Reply.continued_sample`
excludes this fallback for continuing steps. -/
def sample (ctx : ResolveContext) (s : State) (q : Request) : Belay.Core.Run State Event Unit Reply :=
  match runScriptStep ctx s.clock s.index s.connection q.statement q.values with
  | .ended _ => stopped q
  | .continued output next _ =>
    match Reply.sample? output with
    | none => stopped q
    | some reply => returned q reply (s.advance next)

/-- For every context, state and request, {name}`Admits` includes the record
from {name}`sample`. Proof sketch: use the stopped trace or the first execution's
sample, which exists by {name}`Reply.continued_sample` and is permitted by
{name}`Reply.sample_allowed`. -/
theorem admits_sample (ctx : ResolveContext) (s : State) (q : Request) :
    Admits ctx s q (sample ctx s q) := by
  unfold Admits sample
  cases h : runScriptStep ctx s.clock s.index s.connection q.statement q.values with
  | ended => exact .inl rfl
  | continued output next others =>
    have member : ({output, next} : StatementExecution) ∈
        (RunStep.continued output next others).executions := List.mem_cons_self
    obtain ⟨reply, hs⟩ := Reply.continued_sample h _ member
    change Reply.sample? output = some reply at hs
    simp only [hs]
    exact ⟨_, member, reply, Reply.sample_allowed _ _ hs, rfl⟩

/-- Single-connection semantics for arbitrary host programs in the given profile. -/
def specification (ctx : ResolveContext) : Belay.Core.StepSpec Command State Event Unit where
  step := fun {X} s cmd => match X, cmd with
    | _, .issue q => Admits ctx s q
  total := by
    intro X s cmd
    cases cmd with
    | issue q => exact ⟨_, admits_sample ctx s q⟩


/-- Run a finite host program by following the first execution of each
request. The full trace is retained through the first stop. -/
def run (ctx : ResolveContext) {A : Type} :
    Belay.Core.Program Command A → State → Belay.Core.Run State Event Unit A
  | .done a, s => ⟨[], .ret a s⟩
  | .ask (.issue q) k, s =>
    match sample ctx s q with
    | ⟨es, .ret reply t⟩ => (run ctx (k reply) t).prepend es
    | ⟨es, .unsupported reason⟩ => ⟨es, .unsupported reason⟩
    | ⟨es, .diverged⟩ => ⟨es, .diverged⟩

/-- For every context, finite host program and initial state, {name}`run`
produces a complete execution under {name}`specification`.
Proof sketch: induct on the program. {name}`admits_sample` supplies the first
record. Only a return needs induction at its own reply and successor. -/
theorem executes_run (ctx : ResolveContext) {A : Type}
    (p : Belay.Core.Program Command A) (s : State) :
    Belay.Core.Executes (specification ctx) p s (run ctx p s) := by
  induction p generalizing s with
  | done a => exact .done a s
  | ask cmd k ih =>
    cases cmd with
    | issue q =>
      have h := admits_sample ctx s q
      rw [run]
      generalize sample ctx s q = record at *
      obtain ⟨es, outcome⟩ := record
      cases outcome with
      | ret reply t => exact .returned h (ih reply t)
      | unsupported => exact .unsupported h
      | diverged => exact .diverged h

/-- In execution mode, from any state valid under the context profile,
every permitted returning command preserves validity of the connection,
including the rollback state. Proof sketch: recover the selected execution
and apply {name}`runScriptStep_valid` to its membership proof. -/
theorem step_valid {ctx : ResolveContext} (mode : ctx.mode = .execution)
    {s : State} (valid : s.connection.state.Holds (Database.Valid ctx.profile))
    {X : Type} {cmd : Command X} {events : List Event} {x : X} {t : State}
    (h : (specification ctx).step s cmd ⟨events, .ret x t⟩) :
    t.connection.state.Holds (Database.Valid ctx.profile) := by
  cases cmd with
  | issue q =>
    change Admits ctx s q _ at h
    unfold Admits at h
    cases step : runScriptStep ctx s.clock s.index s.connection q.statement q.values with
    | ended =>
      rw [step] at h
      rcases h with stoppedStep | ⟨found, member, reply, _, eq⟩
      · cases stoppedStep
      · simp only [returned, Belay.Core.Run.mk.injEq, Belay.Core.Outcome.ret.injEq] at eq
        rw [eq.2.2]
        exact partialExecutions_valid ctx s.clock s.index q.statement q.values mode valid found member
    | continued output next others =>
      rw [step] at h
      obtain ⟨found, member, reply, _, eq⟩ := h
      simp only [returned, Belay.Core.Run.mk.injEq, Belay.Core.Outcome.ret.injEq] at eq
      rw [eq.2.2]
      exact runScriptStep_valid ctx s.clock s.index q.statement q.values mode rfl valid found
        (by rw [step]; exact member)

/-- For every execution-mode context, finite program, valid starting state,
trace, result and successor, a permitted returning run ends in a valid state.
Proof sketch: induct over execution records and pass {name}`step_valid` to
the continuation at its actual intermediate state. Stopped runs cannot return. -/
theorem execution_valid {ctx : ResolveContext} (mode : ctx.mode = .execution)
    {A : Type} {p : Belay.Core.Program Command A} {s : State}
    (valid : s.connection.state.Holds (Database.Valid ctx.profile))
    {events : List Event} {a : A} {t : State}
    (h : Belay.Core.Executes (specification ctx) p s ⟨events, .ret a t⟩) :
    t.connection.state.Holds (Database.Valid ctx.profile) := by
  generalize eq : (⟨events, .ret a t⟩ : Belay.Core.Run State Event Unit A) = r at h
  induction h generalizing events with
  | done => cases eq; exact valid
  | returned step later ih =>
    rename_i X cmd k s es x u r
    cases r with
    | mk trace outcome =>
      cases eq
      exact ih (step_valid mode valid step) rfl
  | unsupported | diverged => cases eq

end Belay.Sqlite.Interaction
