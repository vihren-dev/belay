import BelaySqlite.CleanupClient
import BelaySqlite.CleanupPredicate
import BelaySqlite.Meaning

set_option doc.verso true

/-! Characterize one checked step on both the visible and saved sessions
tables. Counts and deletion depend only on the current rows. -/

namespace BelaySqlite.Cleanup
open Belay.Sqlite.Model BelayFoundations.Exec

/-- Session with the specified rows, saved image, counters and host position.
The pinned initial settings are off. No clock is needed. -/
def session (rows : List Row) (saved : Option (List Row)) (counters : Counters) (index : Nat) :
    Session :=
  { connection := { database := database rows, snapshot := saved.map database, counters }, index }

/-- Expected reply and complete successor for each command. This mathematical
description uses list filtering. The executable operator uses indexed families. -/
def answer (b : Bool) (cmd : Command) (rows : List Row) (saved : Option (List Row))
    (counters : Counters) (index : Nat) : Reply × Session :=
  let n := (rows.filter (selected b)).length
  let next := session rows saved counters (index + 1)
  match cmd with
  | .count => (counted n, next)
  | .purge => (.done n, session (rows.filter (selected (!b))) saved
      (counters.apply { changes := some n, total := n }) (index + 1))
  | .start => match saved with
    | none => (.done 0, session rows (some rows) counters (index + 1))
    | some _ => (.error 1, next)
  | .save => match saved with
    | none => (.error 1, next)
    | some _ => (.done 0, session rows none counters (index + 1))
  | .undo => match saved with
    | none => (.error 1, next)
    | some original => (.done 0, session original none counters (index + 1))

variable (b : Bool) (cmd : Command) (rows : List Row) (saved : Option (List Row))
  (counters : Counters) (index : Nat)

/-- For either polarity and any rows, saved image, counters and index
in {name}`session`, the COUNT {name}`request` resolves in execution mode
under {name}`Profile.pinned` to {name}`query` of that polarity with no
subqueries. The connection's {name}`Connection.resolveState` is unchanged.
Proof sketch: split the optional snapshot and polarity and reduce the resolver. -/
theorem resolve_count :
    resolveStatement ⟨.pinned, .execution⟩ (session rows saved counters index).connection.resolveState
      (request b .count).written =
    .ok (.query (query b) [], (session rows saved counters index).connection.resolveState) := by
  cases b <;> cases saved <;> rfl

/-- For either polarity and any rows, saved image, counters and index
in {name}`session`, the DELETE {name}`request` resolves in execution mode
under {name}`Profile.pinned` to deletion on table zero with {name}`predicate`
of that polarity, no returning columns, no subqueries and no write rules.
The connection's {name}`Connection.resolveState` is unchanged.
Proof sketch: reduce the written syntax in both transaction states with
each comparison. -/
theorem resolve_purge :
    resolveStatement ⟨.pinned, .execution⟩ (session rows saved counters index).connection.resolveState
      (request b .purge).written =
    .ok (.delete 0 (some (predicate b)) [] [] none,
      (session rows saved counters index).connection.resolveState) := by
  cases b <;> cases saved <;> rfl

/-- Erase the diagnostic only after computing the full program. -/
private def project (p : Program Ops (Result × Session)) : Program Ops (Reply × Session) :=
  p.bind fun x => .ret (x.1.reply, x.2)

/-- COUNT returns the selected cardinality and preserves the connection.
Proof sketch: reduce the two resolved comparisons, project the occurrence
list, and eliminate the empty counter update. -/
private theorem count_step :
    project (step .pinned (request b .count) (session rows saved counters index) evaluate) =
      .ret (answer b .count rows saved counters index) := by
  have raw : project (step .pinned (request b .count) (session rows saved counters index) evaluate) =
      .ret (counted (pick b rows).length, session rows saved (counters.apply {}) (index + 1)) := by
    cases b <;> rfl
  rw [raw, pick_eq, Counters.apply_default]
  rfl

/-- DELETE publishes the complement and reports its own change count.
Proof sketch: reduce the two filter operators. Project both selections
through the finite family laws. -/
private theorem purge_step :
    project (step .pinned (request b .purge) (session rows saved counters index) evaluate) =
      .ret (answer b .purge rows saved counters index) := by
  unfold answer
  rw [← pick_eq, ← pick_eq]
  cases b <;> rfl

/-- Projecting a program can give an immediate return only when its input
already returned a reply on precisely that session. Proof sketch: cases on
the outer program constructor. A gap and a question stay visible. -/
private theorem recover (p : Program Ops (Result × Session)) (a : Reply × Session)
    (h : project p = .ret a) : ∃ r, p = .ret (r, a.2) ∧ r.reply = a.1 := by
  cases p with
  | ret x =>
    obtain ⟨r, t⟩ := x
    cases h
    exact ⟨r, rfl, rfl⟩
  | gap | ask => cases h

/-- For either polarity and every cleanup command, start with any rows,
optional saved image, counters and index in {name}`session`. Under
{name}`Profile.pinned` with {name}`evaluate`, {name}`step` on the cleanup
{name}`request` returns immediately. Its result has the reply specified
by {name}`answer`, and its successor is exactly the session in that pair.
Proof sketch: erase occurrence keys with the selection law. Split the
command and snapshot. Reduce preparation and publication for each shape. -/
theorem exact_step :
    ∃ r : Result, step .pinned (request b cmd) (session rows saved counters index) evaluate =
      .ret (r, (answer b cmd rows saved counters index).2) ∧
      r.reply = (answer b cmd rows saved counters index).1 := by
  apply recover
  cases cmd with
  | count => exact count_step b rows saved counters index
  | purge => exact purge_step b rows saved counters index
  | start | save | undo => cases saved <;> rfl

/-- For either polarity, every cleanup command and every public world,
start with any rows, optional saved image, counters and index in
{name}`session`. With {name}`evaluate` and {name}`Profile.pinned`,
{name}`admitsWith` for the cleanup {name}`request` holds exactly when
the observation is {name}`Option.some` of the reply and successor in
{name}`answer`. This includes control errors and excludes a stop.
Proof sketch: interpret the returned pair from {name}`exact_step`. -/
theorem admission (u : World Public) (o : Option (Reply × Session)) :
    admitsWith evaluate .pinned u (session rows saved counters index) (request b cmd) o ↔
      o = some (answer b cmd rows saved counters index) := by
  obtain ⟨r, eq, reply⟩ := exact_step b cmd rows saved counters index
  unfold admitsWith
  rw [eq]
  constructor
  · rintro ⟨e, h, rfl⟩
    change End.value _ = e at h
    subst e
    simp [observation, reply]
  · rintro rfl
    exact ⟨_, rfl, by simp [observation, run, reply]⟩

/-- For either polarity, every {name}`ResolveContext` and every
{name}`ResolveState`, {name}`resolveStatement` succeeds on each control
{name}`request`. Start resolves to BEGIN and saves the current catalog
unless one is already saved. Save resolves to COMMIT and clears the saved
catalog. Undo resolves to ROLLBACK and clears the saved catalog after
restoring it if present. Otherwise the current catalog stays unchanged.
All other fields stay unchanged in each case.
Proof sketch: specialize the resolver to the written control forms,
leaving the incoming catalog arbitrary. -/
theorem resolve_controls (ctx : ResolveContext) (s : ResolveState) :
    resolveStatement ctx s (request b .start).written =
      .ok (.begin, { s with saved := s.saved.getD s.catalog }) ∧
    resolveStatement ctx s (request b .save).written = .ok (.commit, { s with saved := none }) ∧
    resolveStatement ctx s (request b .undo).written =
      .ok (.rollback, { s with catalog := s.saved.getD s.catalog, saved := none }) :=
  ⟨rfl, rfl, rfl⟩

end BelaySqlite.Cleanup
