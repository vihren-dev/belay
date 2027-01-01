import SqliteMigration.Interaction

set_option doc.verso true

/-! On one connection all three transaction controls have one reply and
one successor. SQL errors still resume the client with an advanced index. -/

namespace SqliteMigration

open Belay.Core Belay.Sqlite Belay.Sqlite.Interaction Belay.Sqlite.Model
open BelaySqlite (Session)

/-- Transaction controls have no parameters. Each supported request selects
its own effect. BEGIN modes share an effect at the single-connection boundary. -/
inductive Control : Request → BelaySqlite.Effect → Prop where
  /-- All BEGIN modes request a snapshot. -/
  | begin (mode : Syntax.BeginMode) : Control ⟨.begin mode, []⟩ .begin
  /-- COMMIT requests publication. -/
  | commit : Control ⟨.commit, []⟩ .commit
  /-- ROLLBACK requests restoration. -/
  | rollback : Control ⟨.rollback, []⟩ .rollback

/-- A request belongs to the control scope if it selects one control effect. -/
def Control.scope (q : Request) : Prop := ∃ e, Control q e

/-- Any two reference replies with equal public values are equal.
Proof sketch: compare constructors and then their payloads. -/
private theorem reply_inj (a b : Reply) : reply a = reply b ↔ a = b := by
  cases a <;> cases b <;> simp [reply]

/-- At every state and request where the reference admits exactly one return,
the two steps agree if the replacement admits exactly its projection.
Proof sketch: the request-only stop cannot be a return. For each reply,
injectivity recovers the answer and the reference supplies its joint successor. -/
theorem stepOfUniqueReturn {ctx : ResolveContext} {admit : Admission} {s : State} {q : Request}
    {a : Reply} {u : State}
    (reference : ∀ r, Admits ctx s q r ↔ r = returned q a u)
    (fresh : ∀ o, admit (view s) (request q) o ↔ o = some (reply a, view u)) :
    Step ctx admit s q := by
  constructor
  · change _ ↔ Admits ctx s q _
    rw [reference, fresh]
    simp [returned, stopped]
  · intro b t
    change _ ↔ ∃ z, Admits ctx s q (returned q b z) ∧ view z = t
    simp only [fresh, reference, Option.some.injEq, Prod.mk.injEq, reply_inj]
    simp only [returned, Run.mk.injEq, Outcome.ret.injEq]
    constructor
    · rintro ⟨rfl, rfl⟩
      exact ⟨u, ⟨rfl, rfl, rfl⟩, rfl⟩
    · rintro ⟨z, ⟨_, rfl, rfl⟩, rfl⟩
      exact ⟨rfl, rfl⟩

/-- For a continued reference control with no alternatives and either
a zero change count or error 1, all and only the records with its reply and
advanced successor are admitted. Proof sketch: specialize {name}`Admits`
to a singleton execution. Compare the three reply constructors. -/
private theorem single (ctx : ResolveContext) (s : State) (q : Request)
    (failed : Bool) (next : Connection)
    (h : runScriptStep ctx s.clock s.index s.connection q.statement q.values =
      .continued (if failed then .error 1 else .done 0) next []) (record : Run State Event Unit Reply) :
    Admits ctx s q record ↔
      record = returned q (if failed then .error 1 else .done 0) (s.advance next) := by
  let permits := runScriptPermits ctx s.clock s.index s.connection q.statement q.values
  have one (a : Reply) : Reply.Allowed permits (if failed then .error 1 else .done 0) a ↔
      a = if failed then .error 1 else .done 0 := by
    cases failed <;> cases a <;> simp [Reply.Allowed, Output.Permits, eq_comm]
  unfold Admits
  rw [h]
  simp only [RunStep.executions, List.mem_singleton, exists_eq_left]
  change (∃ a, Reply.Allowed permits _ a ∧ _) ↔ _
  simp only [one, exists_eq_left]

/-- For each supported control at any reference state, the reference step
matches any admission that publishes the corresponding effect and advances
the clock index exactly once. Proof sketch: use the reference transition
equation for each command. Split on the snapshot to account for both errors
and success. Compare all fields of the successor after publication. -/
theorem Control.step (ctx : ResolveContext) (admit : Admission) (s : State)
    {q : Request} {e : BelaySqlite.Effect} (h : Control q e)
    (publish : ∀ o, admit (view s) (request q) o ↔
      o = some (((view s).connection.publish e).1, (view s).advance ((view s).connection.publish e).2)) :
    Step ctx admit s q := by
  cases h with
  | begin m =>
    have run := runScriptStep_begin_eq (connection := s.connection) (parameters := [])
      (clock := s.clock) (index := s.index) (resolveStatement_begin ctx s.connection.resolveState m)
    cases hs : s.connection.state.snapshot with
    | none =>
      rw [hs] at run
      apply stepOfUniqueReturn (single ctx s ⟨.begin m, []⟩ false _ run)
      simpa [BelaySqlite.Connection.publish, view, hs, Session.advance, State.advance, reply] using publish
    | some db =>
      rw [hs] at run
      apply stepOfUniqueReturn (single ctx s ⟨.begin m, []⟩ true _ run)
      simpa [BelaySqlite.Connection.publish, view, hs, Session.advance, State.advance, reply] using publish
  | commit =>
    have run := runScriptStep_commit_eq (connection := s.connection) (parameters := [])
      (clock := s.clock) (index := s.index) (resolveStatement_commit ctx s.connection.resolveState)
    cases hs : s.connection.state.snapshot with
    | none =>
      rw [hs] at run
      apply stepOfUniqueReturn (single ctx s ⟨.commit, []⟩ true _ run)
      simpa [BelaySqlite.Connection.publish, view, hs, Session.advance, State.advance, reply] using publish
    | some db =>
      rw [hs] at run
      apply stepOfUniqueReturn (single ctx s ⟨.commit, []⟩ false _ run)
      simpa [BelaySqlite.Connection.publish, view, hs, Session.advance, State.advance, reply] using publish
  | rollback =>
    have run := runScriptStep_rollback_eq (connection := s.connection) (parameters := [])
      (clock := s.clock) (index := s.index) (resolveStatement_rollback ctx s.connection.resolveState)
    cases hs : s.connection.state.snapshot with
    | none =>
      rw [hs] at run
      apply stepOfUniqueReturn (single ctx s ⟨.rollback, []⟩ true _ run)
      simpa [BelaySqlite.Connection.publish, view, hs, Session.advance, State.advance, reply] using publish
    | some db =>
      rw [hs] at run
      apply stepOfUniqueReturn (single ctx s ⟨.rollback, []⟩ false _ run)
      simpa [BelaySqlite.Connection.publish, view, hs, Session.advance, State.advance, reply] using publish

/-- Every control effect in every session must admit exactly its published
reply with the advanced successor. This excludes a simultaneous gap. -/
def Control.Publishes (admit : Admission) : Prop :=
  ∀ s q e, Control q e → ∀ o, admit s (request q) o ↔
    o = some ((s.connection.publish e).1, s.advance (s.connection.publish e).2)

/-- If every control admits just the result of publication with one advance,
every finite adaptive control client from any initial state has exactly the
same observations as the reference. This includes continuation after invalid
controls. Proof sketch: use {name}`Control.step` at each command. All states
qualify, so the successor condition of {name}`SqliteMigration.clients` is trivial. -/
theorem Control.clients {A : Type} (ctx : ResolveContext) (admit : Admission)
    (publish : Control.Publishes admit)
    {p : Program Command A} (ok : InScope Control.scope p) (s : State)
    (o : Run Session Event Unit A) :
    (∃ r, Executes (specification ctx) p s r ∧ project r = o) ↔ Observes admit p (view s) o := by
  apply SqliteMigration.clients ctx admit Control.scope (fun _ => True) _ _ ok trivial
  · rintro start _ q ⟨e, h⟩
    exact h.step ctx admit start (publish (view start) q e h)
  · intros
    trivial

/-- For any admission that publishes controls, two observations of a finite
control client from the same session coincide. Proof sketch: induct on the
client. Each publication fixes its reply and successor. Continue at that pair. -/
private theorem unique {A : Type} {admit : Admission} (publish : Control.Publishes admit)
    {p : Program Command A} (ok : InScope Control.scope p) {s : Session} {o r : Run Session Event Unit A}
    (left : Observes admit p s o) (right : Observes admit p s r) : o = r := by
  induction ok generalizing s o r with
  | done a => cases left; cases right; rfl
  | @ask q k member _ ih =>
    obtain ⟨e, h⟩ := member
    have impossible (stop : admit s (request q) none) : False := by
      cases (publish s q e h _).mp stop
    cases left with
    | stop gap => exact (impossible gap).elim
    | returned a tail =>
      cases right with
      | stop gap => exact (impossible gap).elim
      | returned b rest =>
        have same := ((publish s q e h _).mp a).trans ((publish s q e h _).mp b).symm
        simp only [Option.some.injEq, Prod.mk.injEq, reply_inj] at same
        obtain ⟨rfl, rfl⟩ := same
        rw [ih _ tail rest]

/-- If the admission publishes controls, every finite control client from
any reference state admits exactly the projected sample of {name}`run`.
Proof sketch: {name}`executes_run` supplies this observation through
{name}`Control.clients`. Deterministic publication excludes any other one. -/
theorem Control.sample {A : Type} (ctx : ResolveContext) (admit : Admission)
    (publish : Control.Publishes admit) {p : Program Command A} (ok : InScope Control.scope p)
    (s : State) (o : Run Session Event Unit A) :
    Observes admit p (view s) o ↔ o = project (run ctx p s) := by
  have observed := (Control.clients ctx admit publish ok s _).mp ⟨_, executes_run ctx p s, rfl⟩
  exact ⟨fun h => unique publish ok h observed, fun eq => eq.symm ▸ observed⟩

end SqliteMigration
