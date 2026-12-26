module

import all Belay.Sqlite.Model.Execution.Dispatch.SchemaStep
public import Belay.Sqlite.Model.Execution.Dispatch.SessionStep
import Belay.Sqlite.Model.Catalog.SchemaLaws
import all Belay.Sqlite.Model.Execution.Dispatch.SessionJournal
import all Belay.Sqlite.Model.Execution.Dispatch.SessionStep
import all Belay.Sqlite.Model.Execution.Dispatch.SystemStep
import all Belay.Sqlite.Model.Execution.State.System

public section

set_option doc.verso true

/-! Framing of private images and projection of a sequential execution. -/

namespace Belay.Sqlite.Model

/-- Recording journal and invalidation effects preserves the chosen
session, including its counters and settings. Proof sketch: retiring
statements changes only the cache. -/
@[simp] theorem SqliteHandle.completed_session (h : SqliteHandle) (plan : SchemaPlan)
    (wanted : Requests) (x : SchemaExecution) :
    (h.completed plan wanted x).session = x.next := by
  unfold completed
  simp only [apply_ite SqliteHandle.session, expire, ite_self]

namespace SqliteSystem

/-- The selected handle contains exactly the session of this alternative
after publication. Proof sketch: every branch places it first. -/
theorem session_publish (s : SqliteSystem) (id : Int) (h : SqliteHandle)
    (plan : SchemaPlan) (wanted : Requests) (x : SchemaExecution) :
    ((s.publishSession id h plan wanted x).handles.lookup id).map SqliteHandle.session = some x.next := by
  unfold publishSession
  split
  · split <;> simp [putHandle]
  · simp [putHandle]

/-- For a prepared direct call with no competing lock, reading the
selected handle back yields exactly the outputs and successor sessions
of the plan in order. This includes both schemas, settings and counters.
Proof sketch: empty peer locks make the journal proceed. Read back the
first execution and use {name}`session_publish` on each alternative. -/
theorem runSession_project (s : SqliteSystem) (id : Int) (before h : SqliteHandle)
    (live : s.handles.lookup id = some before) (ctx : ResolveContext) (sql : Syntax.Statement)
    (p : PreparedSql) (prepared : before.compile (s.locks id before) ctx .v2 sql = .ok (.ready h p))
    (free : s.locks id h = []) (clock : Option Clock) (index : Nat) (params : List Value)
    (xs : List SchemaExecution)
    (ran : (p.livePlan h).execute h.session ctx.profile clock index params = .ok xs) :
    ((s.runSession id ctx clock index sql params).executions.map fun x =>
      (x.output, (x.next.handles.lookup id).map SqliteHandle.session)) =
      xs.map (fun x => (x.output, some x.next)) := by
  change ((p.livePlan h).attempts h.session ctx.profile clock index params).bind
    (·.mapM _root_.id) = .ok xs at ran
  cases xs <;> simp [runSession, sessionCoverage, live, prepared, runCompiled, executePlan, free, journal,
    ran, SystemStep.executions, Function.comp_def, session_publish]

/-- A failed direct prepare returns only the SQLite error and the
handle after preparation. Proof sketch: reduce the failed branch. -/
theorem runSession_failed (s : SqliteSystem) (id : Int) (before h : SqliteHandle)
    (live : s.handles.lookup id = some before) (ctx : ResolveContext) (sql : Syntax.Statement)
    (code : Nat) (failed : before.compile (s.locks id before) ctx .v2 sql = .ok (.failed h code))
    (clock : Option Clock) (index : Nat) (params : List Value) :
    s.runSession id ctx clock index sql params = .continued (.error code) (s.putHandle id h) [] := by
  simp [runSession, sessionCoverage, live, failed, runCompiled]


/-- Every file update publishes exactly the MAIN image of its branch
under the selected handle's file key. All other outcomes leave the file
list unchanged. Proof sketch: inspect each early return and project the
published image through the journal update. -/
theorem publishes_main (s : SqliteSystem) (id : Int) (h : SqliteHandle)
    (plan : SchemaPlan) (wanted : Requests) (x : SchemaExecution) :
    (s.publishSession id h plan wanted x).files = s.files ∨
    ∃ file, h.file = some file ∧ x.next.state.snapshot = none ∧
      (s.publishSession id h plan wanted x).files = (s.store file x.next.state.database.main).files := by
  unfold publishSession
  split
  · rename_i file same idle
    split
    · exact .inl rfl
    · exact .inr ⟨file, same, idle, by simp⟩
  · exact .inl rfl

/-- For an unlocked peer on the same file, a refresh sets visible MAIN
and any saved MAIN to {lit}`db`. Visible TEMP and any saved TEMP are unchanged. Proof sketch: the two replacements of MAIN retain TEMP.
Split on the saved transaction and on schema invalidation. -/
theorem refresh_private (file : String) (db : Database) (ddl : Bool) (h : SqliteHandle)
    (shared : h.file = some file) (idle : h.access = .unlocked) :
    let next := (notifyPeer file db ddl h).session.state
    next.database.main = db ∧ next.database.temp = h.session.state.database.temp ∧
      next.snapshot.map Schemas.temp = h.session.state.snapshot.map Schemas.temp ∧
      next.snapshot.map Schemas.main = h.session.state.snapshot.map (fun _ => db) := by
  cases snap : h.session.state.snapshot <;> cases ddl <;>
    simp [notifyPeer, shared, idle, refresh, SqliteHandle.withMain, SqliteHandle.current, snap]

end SqliteSystem
end Belay.Sqlite.Model
