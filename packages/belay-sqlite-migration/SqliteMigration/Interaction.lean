import Belay.Sqlite.Program.Interaction
import BelaySqlite.Exec

set_option doc.verso true

/-! Compare both engines on the same host program. At an incomplete step, a stop and
a concrete response can both be observable. The continuation sees its own response. -/

namespace SqliteMigration

open Belay.Core Belay.Sqlite Belay.Sqlite.Interaction Belay.Sqlite.Model
open BelaySqlite (Session)

/-- The host state includes the actual external clock, index, both database
images, settings and counters. The reference's internal script clock is unused
by this interface. A saved image equal to the current one still denotes BEGIN. -/
def view (s : State) : Session :=
  { clock := s.clock, index := s.index
    connection := { database := s.connection.state.database
                    snapshot := s.connection.state.snapshot
                    counters := s.connection.state.counters
                    foreignKeys := s.connection.foreignKeys
                    recursiveTriggers := s.connection.recursiveTriggers } }

/-- Keep the written statement and every binding in order. -/
def request (q : Request) : BelaySqlite.Request := ⟨q.statement, q.values⟩

/-- Keep the order and multiplicity of rows, direct change count or primary error code. -/
def reply : Reply → BelaySqlite.Reply
  | .rows rows => .rows rows
  | .done n => .done n
  | .error code => .error code

/-- Every replacement reply can reach the original host interface. Thus
quantification over the host reply type tests every replacement reply.
Proof sketch: reconstruct each constructor with its original payload. -/
theorem reply_complete (a : BelaySqlite.Reply) : ∃ b, reply b = a := by
  cases a with
  | rows values => exact ⟨.rows values, rfl⟩
  | done changes => exact ⟨.done changes, rfl⟩
  | error code => exact ⟨.error code, rfl⟩

/-- The replacement admits a step for each allowed reply and its joint successor.
Admission of {lit}`none` means the request can stop without a reply. -/
abbrev Admission := Session → BelaySqlite.Request → Option (BelaySqlite.Reply × Session) → Prop

/-- Compare one request at one state. Check stops separately from replies so
that incomplete steps retain every alternative in {name}`partialExecutions`. -/
structure Step (ctx : ResolveContext) (admit : Admission) (s : State) (q : Request) : Prop where
  /-- A stop is possible exactly when the reference admits the same attempted request. -/
  stop : admit (view s) (request q) none ↔ (specification ctx).step s (.issue q) (stopped q)
  /-- Each public reply and successor is possible exactly when a single reference
  transition delivers the same reply and projects to that successor. -/
  returns : ∀ a t, admit (view s) (request q) (some (reply a, t)) ↔
    ∃ u, (specification ctx).step s (.issue q) (returned q a u) ∧ view u = t

variable {A : Type}

/-- Keep the full trace and client answer. Project just the final state on return.
Unsupported and divergent outcomes retain their distinct kinds. -/
def project (r : Run State Event Unit A) : Run Session Event Unit A :=
  ⟨r.events, match r.outcome with
    | .ret a t => .ret a (view t)
    | .unsupported why => .unsupported why
    | .diverged => .diverged⟩

/-- A finite client belongs to a scope if every request, including all requests
after any reply, belongs to that scope. A pure return always qualifies. -/
inductive InScope (scope : Request → Prop) : Program Command A → Prop where
  /-- The client can finish without any request. -/
  | done (a : A) : InScope scope (.done a)
  /-- The request and every possible continuation stay in scope. -/
  | ask {q : Request} {k : Reply → Program Command A} :
      scope q → (∀ a, InScope scope (k a)) → InScope scope (.ask (.issue q) k)

/-- All observations of the replacement on a finite adaptive program. A run
either completes or stops with its exact prefix and attempted request. -/
inductive Observes (admit : Admission) : Program Command A → Session → Run Session Event Unit A → Prop where
  /-- Completion keeps the current state and emits no events. -/
  | done (a : A) (s : Session) : Observes admit (.done a) s ⟨[], .ret a s⟩
  /-- A gap has the attempted request as its last event. -/
  | stop {q : Request} {k : Reply → Program Command A} {s} :
      admit s (request q) none →
      Observes admit (.ask (.issue q) k) s ⟨[.request q], .unsupported ()⟩
  /-- After any admitted reply, including a SQL error, the host may continue
  on the same branch from its successor. -/
  | returned {q : Request} {k : Reply → Program Command A} {s a t r} :
      admit s (request q) (some (reply a, t)) → Observes admit (k a) t r →
      Observes admit (.ask (.issue q) k) s (r.prepend [.request q, .response a])

/-- Every reference command either stops at the attempted request or returns
the requested reply and its successor. Proof sketch: inspect both arms of
{name}`Admits`, including the returning alternatives of an incomplete step. -/
private theorem shape {ctx : ResolveContext} {s : State} {q : Request} {record}
    (h : (specification ctx).step s (.issue q) record) :
    record = stopped q ∨ ∃ a t, record = returned q a t := by
  change Admits ctx s q record at h
  unfold Admits at h
  split at h
  · rcases h with stop | ⟨_, _, a, _, eq⟩
    · exact .inl stop
    · exact .inr ⟨a, _, eq⟩
  · obtain ⟨_, _, a, _, eq⟩ := h
    exact .inr ⟨a, _, eq⟩

/-- For every context, replacement admission, scope and invariant, assume that
on all invariant states each scoped request matches in both directions and
each reference return preserves the invariant. Then every finite client in
scope from any invariant state has exactly the same observations. These
include ordered events, the final state and answer or the stopped prefix.
Proof sketch: induct on the scoped client. For a response, choose the matching
joint successor and apply the induction hypothesis to that reply's continuation.
Stops end the branch immediately. The reference admits no divergent step. -/
theorem clients (ctx : ResolveContext) (admit : Admission) (scope : Request → Prop)
    (inv : State → Prop)
    (agree : ∀ s, inv s → ∀ q, scope q → Step ctx admit s q)
    (closed : ∀ s, inv s → ∀ q, scope q → ∀ a u,
      (specification ctx).step s (.issue q) (returned q a u) → inv u)
    {p : Program Command A} (ok : InScope scope p) {s : State} (start : inv s)
    (o : Run Session Event Unit A) :
    (∃ r, Executes (specification ctx) p s r ∧ project r = o) ↔ Observes admit p (view s) o := by
  induction ok generalizing s o with
  | done a =>
    constructor
    · rintro ⟨_, run, rfl⟩
      cases run
      exact .done _ _
    · intro run
      cases run
      exact ⟨_, .done _ _, rfl⟩
  | @ask q k member _ ih =>
    have law := agree s start q member
    constructor
    · rintro ⟨_, run, rfl⟩
      cases run with
      | returned step tail =>
        rcases shape step with eq | ⟨a, u, eq⟩
        · cases eq
        cases eq
        exact .returned ((law.returns _ _).mpr ⟨_, step, rfl⟩)
          ((ih _ (closed s start q member _ _ step) _).mp ⟨_, tail, rfl⟩)
      | unsupported step =>
        rcases shape step with eq | ⟨_, _, eq⟩
        · cases eq
          exact .stop (law.stop.mpr step)
        · cases eq
      | diverged step =>
        rcases shape step with eq | ⟨_, _, eq⟩ <;> cases eq
    · intro run
      cases run with
      | stop gap => exact ⟨_, .unsupported (law.stop.mp gap), rfl⟩
      | @returned _ _ _ a t _ ans tail =>
        obtain ⟨u, step, rfl⟩ := (law.returns a t).mp ans
        obtain ⟨r, hr, rfl⟩ := (ih a (closed s start q member a u step) _).mpr tail
        exact ⟨_, .returned step hr, rfl⟩

end SqliteMigration
