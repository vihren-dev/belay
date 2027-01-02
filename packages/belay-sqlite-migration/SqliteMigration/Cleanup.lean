import SqliteMigration.CleanupCountDelete
import SqliteMigration.Controls

set_option doc.verso true

/-! Match both engines on every finite adaptive client in the cleanup
alphabet. A control error is an ordinary reply, so the proof must also
cover requests issued after a failed transaction command. -/

namespace SqliteMigration.Cleanup
open Belay.Core Belay.Sqlite Belay.Sqlite.Interaction Belay.Sqlite.Model
open BelaySqlite (Session Public admitsWith)
open BelayFoundations.Exec (World)
open BelaySqlite.Cleanup (session schema evaluate admission answer resolve_count resolve_purge)

/-- Use the same execution context on each reference request. -/
def ctx : ResolveContext := ⟨.pinned, .execution⟩

/-- Issue the public cleanup statement unchanged, including its empty bindings. -/
def host (b : Bool) (cmd : BelaySqlite.Cleanup.Command) : Request :=
  let q := BelaySqlite.Cleanup.request b cmd
  ⟨q.written, q.values⟩

/-- A request is in scope exactly when one of the five commands at the
chosen polarity issues it. -/
def scope (b : Bool) (q : Request) : Prop := ∃ cmd, q = host b cmd

/-- The cleanup extension of the pinned evaluator, at fixed public decisions. -/
def replacement (u : World Public) : Admission := admitsWith evaluate .pinned u

/-- A session qualifies if it has no clock, the pinned settings and the
sessions schema on the visible image and any saved image. Allow every
row list, counter state and index, including those after errors. -/
def valid (v : Session) : Prop := ∃ rows saved c i, v = session rows saved c i

/-- Reconstruct the reference state, including its separate script clock. -/
private def restore (clock : Nat → Int) (v : Session) : State :=
  ⟨v.clock, v.index, ⟨⟨v.connection.database, v.connection.snapshot, clock, v.connection.counters⟩,
    v.connection.foreignKeys, v.connection.recursiveTriggers⟩⟩

/-- A fresh reference connection with the initial session table. -/
def initial (rows : List Row) : State := restore (fun _ => 0) (BelaySqlite.Cleanup.initial rows)

/-- For each polarity and public world, every scoped command at a valid
state has the same stops, replies and projected successors in both engines.
Proof sketch: recover the reference state from its public fields and script
clock. Use the control law for transaction commands. For reads and writes
use actual resolution and the unique reference interaction. -/
theorem agree (b : Bool) (u : World Public) (s : State) (h : valid (view s))
    (q : Request) (member : scope b q) : Step ctx (replacement u) s q := by
  obtain ⟨rows, saved, c, i, eq⟩ := h
  obtain ⟨cmd, rfl⟩ := member
  let start := restore s.connection.state.clock (session rows saved c i)
  have heq : s = start := congrArg (restore s.connection.state.clock) eq
  rw [heq]
  have sole := admission b cmd rows saved c i u
  cases cmd with
  | start =>
    apply Control.step ctx _ start (.begin .plain)
    cases saved <;> exact sole
  | save =>
    apply Control.step ctx _ start .commit
    cases saved <;> exact sole
  | undo =>
    apply Control.step ctx _ start .rollback
    cases saved <;> exact sole
  | count =>
    exact stepOfUniqueReturn (CleanupCount.admits ctx start (host b .count).statement b
      ⟨schema, rows⟩ (resolve_count b rows saved c i) rfl) sole
  | purge =>
    exact stepOfUniqueReturn (CleanupCount.deleteAdmits ctx start (host b .purge).statement b
      ⟨schema, rows⟩ (resolve_purge b rows saved c i) rfl) sole

/-- Every admitted response to a scoped request from a valid session
keeps the schema and settings. Proof sketch: specialize the exact
admission and inspect the session reached by each command. -/
private theorem preserved {b : Bool} {u : World Public} {v : Session} (h : valid v)
    {q : Request} (member : scope b q) {a : BelaySqlite.Reply} {t : Session}
    (ans : replacement u v (request q) (some (a, t))) : valid t := by
  obtain ⟨rows, saved, c, i, rfl⟩ := h
  obtain ⟨cmd, rfl⟩ := member
  have pair := Option.some.inj ((admission b cmd rows saved c i u _).mp ans)
  have eq : t = (answer b cmd rows saved c i).2 := congrArg Prod.snd pair
  rw [eq]
  cases cmd <;> cases saved <;> exact ⟨_, _, _, _, rfl⟩

/-- Every reference response to a scoped request at a valid state has a
valid successor. Proof sketch: transfer the joint reply and successor
by {name}`agree` and use preservation on that very response. -/
theorem closed (b : Bool) (s : State) (h : valid (view s)) (q : Request) (member : scope b q)
    (a : Reply) (t : State) (step : (specification ctx).step s (.issue q) (returned q a t)) :
    valid (view t) := by
  have law := agree b (fun _ => 0) s h q member
  exact preserved h member ((law.returns a (view t)).mpr ⟨t, step, rfl⟩)

variable {A : Type} {p : Program Command A}

/-- From any valid state and for either polarity, each finite scoped client
has precisely the same projected observations as the replacement at every
public world. Proof sketch: use the general client theorem with per-command
agreement and closure, including continuation after SQL errors. -/
theorem clientsFrom (b : Bool) (u : World Public) {s : State} (h : valid (view s))
    (ok : InScope (scope b) p) (o : Run Session Event Unit A) :
    (∃ r, Executes (specification ctx) p s r ∧ project r = o) ↔
      Observes (replacement u) p (view s) o :=
  SqliteMigration.clients ctx (replacement u) (scope b) (valid ∘ view) (agree b u) (closed b) ok h o

/-- On every initial row list, for either fixed polarity, every finite
reply-adaptive cleanup client has exactly the reference traces, answers
and projected final sessions, for all public choices. Proof sketch: the
fresh session has the required schema, no snapshot and known counters.
Apply {name}`clientsFrom`. -/
theorem clients (b : Bool) (u : World Public) (rows : List Row)
    (ok : InScope (scope b) p) (o : Run Session Event Unit A) :
    (∃ r, Executes (specification ctx) p (initial rows) r ∧ project r = o) ↔
      Observes (replacement u) p (BelaySqlite.Cleanup.initial rows) o :=
  clientsFrom b u (s := initial rows) ⟨rows, none, .newConnection, 0, rfl⟩ ok o

/-- The cleanup evaluator has at most one observation on each scoped
client from a valid session. Proof sketch: each answer uniquely fixes the
reply and the still-valid successor. Induct on the chosen continuation. -/
private theorem unique {b : Bool} {u : World Public} (ok : InScope (scope b) p)
    {s : Session} (h : valid s) {o r : Run Session Event Unit A}
    (left : Observes (replacement u) p s o) (right : Observes (replacement u) p s r) : o = r := by
  induction ok generalizing s o r with
  | done a => cases left; cases right; rfl
  | @ask q k member _ ih =>
    obtain ⟨rows, saved, c, i, rfl⟩ := h
    obtain ⟨cmd, rfl⟩ := member
    have sole := admission b cmd rows saved c i u
    cases left with
    | stop gap => cases (sole _).mp gap
    | returned a tail =>
      cases right with
      | stop gap => cases (sole _).mp gap
      | returned d rest =>
        have same := ((sole _).mp a).trans ((sole _).mp d).symm
        have inj (x y : Reply) : reply x = reply y ↔ x = y := by
          cases x <;> cases y <;> simp [reply]
        simp only [Option.some.injEq, Prod.mk.injEq, inj] at same
        obtain ⟨rfl, rfl⟩ := same
        have next := preserved (b := b) ⟨rows, saved, c, i, rfl⟩ ⟨cmd, rfl⟩ a
        rw [ih _ next tail rest]

/-- At every public world, for both polarities and any initial rows,
the projected sample of the reference is the sole observation of each
finite scoped client. Proof sketch: {name}`clients` transfers the reference
sample. Single-valued admission excludes any other observation. -/
theorem sample (b : Bool) (u : World Public) (rows : List Row)
    (ok : InScope (scope b) p) (o : Run Session Event Unit A) :
    Observes (replacement u) p (BelaySqlite.Cleanup.initial rows) o ↔
      o = project (run ctx p (initial rows)) := by
  have observed := (clients b u rows ok _).mp ⟨_, executes_run ctx p (initial rows), rfl⟩
  exact ⟨fun h => unique ok ⟨rows, none, .newConnection, 0, rfl⟩ h observed, fun eq => eq.symm ▸ observed⟩

end SqliteMigration.Cleanup
