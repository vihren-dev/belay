module

public import Belay.Sqlite.Model.Execution.Dispatch.FocusLaws
import all Belay.Sqlite.Model.Execution.Dispatch.InstallLaws
import Belay.Sqlite.Model.Catalog
import all Belay.Sqlite.Model.Execution.Dispatch.DelayedCopy
import all Belay.Sqlite.Model.Execution.Dispatch.SessionPrepare
import all Belay.Sqlite.Model.Execution.Dispatch.SessionJournal
import all Belay.Sqlite.Model.Execution.Dispatch.RowComponents
import all Belay.Sqlite.Model.Execution.Dispatch.SchemaStep
import all Belay.Sqlite.Model.Execution.Dispatch.SchemaTriggers
import all Belay.Sqlite.Model.Execution.Dispatch.SchemaAccess
import all Belay.Sqlite.Model.Execution.State.Connection
import all Belay.Sqlite.Model.Execution.State.System

public section

set_option doc.verso true

/-! Preparation depends on catalog and session metadata, independent of stored rows. -/

namespace Belay.Sqlite.Model.LayoutAssignment

variable (f : Lookup) (id : Int) (h : SqliteHandle) (ctx : ResolveContext) (sql : Syntax.Statement)

/-- For a lookup, identifier and handle, require equal catalog families
before and after applying {name}`schemas` to the live databases and to
the saved databases, if present. Stored rows may change independently. -/
structure StableCatalog : Prop where
  /-- For the given lookup, identifier and handle, projecting
  {name}`Database.catalog` after {name}`schemas` on all live databases
  equals the original family of catalogs. -/
  live : (schemas f (.live id) h.session.state.database).map Database.catalog =
    h.session.state.database.map Database.catalog
  /-- For every database family in the handle snapshot, applying
  {name}`schemas` with the given lookup and saved identifier then
  projecting {name}`Database.catalog` gives the original catalogs.
  There is no condition when the snapshot is absent. -/
  saved : ∀ db ∈ h.session.state.snapshot, (schemas f (.saved id) db).map Database.catalog =
    db.map Database.catalog

/-- Focusing any slot then taking {name}`Connection.resolveState` is
equivalent to looking up the current and optional saved catalogs directly.
Missing slots in either required image give no result. -/
private theorem focus_map (c : SchemaConnection) (slot : SchemaId) :
    (c.focus slot).map Connection.resolveState = do
      let catalog ← (c.state.database.map Database.catalog).get slot
      let saved ← match c.state.snapshot with
        | none => some none
        | some db => some <$> (db.map Database.catalog).get slot
      return { catalog, saved, foreignKeys := c.foreignKeys, recursiveTriggers := c.recursiveTriggers } := by
  cases snap : c.state.snapshot with
  | none => cases get : c.state.database.get slot <;> simp [SchemaConnection.focus, Connection.resolveState, snap, get]
  | some db =>
    cases get : c.state.database.get slot <;> cases before : db.get slot <;>
      simp [SchemaConnection.focus, Connection.resolveState, snap, get, before]

/-- For every lookup, handle identifier and handle, {name}`StableCatalog` holds.
Proof sketch: apply {name}`catalogs_schemas` separately to both images. -/
theorem stableCatalog : StableCatalog f id h :=
  ⟨catalogs_schemas f (.live id) _, fun db _ => catalogs_schemas f (.saved id) db⟩

variable (stable : StableCatalog f id h)
include stable

/-- For every lookup, handle identifier and handle satisfying
{name}`StableCatalog`, applying {name}`onHandle` leaves the optional
{name}`Connection.resolveState` of each slot unchanged, including missing
slots. Without that assumption there is no claim. Proof sketch: compute
the focus from the live catalogs and any saved catalogs. -/
theorem focus_handle (slot : SchemaId) :
    ((onHandle f id h).session.focus slot).map Connection.resolveState =
      (h.session.focus slot).map Connection.resolveState := by
  rw [focus_map, focus_map]
  cases snap : h.session.state.snapshot with
  | none => simp only [onHandle, onConnection, snap, Option.map_none, stable.live]
  | some db => simp only [onHandle, onConnection, snap, Option.map_some, stable.live, stable.saved db (by simp [snap])]

/-- For every lookup, identifier and handle satisfying
{name}`StableCatalog`, every resolution context and every statement,
{name}`SchemaConnection.prepare` returns the same plan or error after
applying {name}`onHandle`. There is no conclusion without stable catalogs.
Proof sketch: preserve the trigger bindings and catalog family. Apply
{name}`focus_handle` first to MAIN and then to any selected destination. -/
theorem prepare_handle :
    (onHandle f id h).session.prepare ctx sql = h.session.prepare ctx sql := by
  have bindings : (onHandle f id h).session.bindings sql = h.session.bindings sql := by
    simp only [SchemaConnection.bindings, onHandle, onConnection, stable.live]
  have live : (onHandle f id h).session.state.database.map Database.catalog =
      h.session.state.database.map Database.catalog := stable.live
  simp only [SchemaConnection.prepare, SchemaConnection.prepareTraced, bindings, live]
  have same := focus_handle f id h stable .main
  cases a : (onHandle f id h).session.focus .main <;> cases b : h.session.focus .main <;>
    simp [a, b] at same
  · rfl
  simp only [same]
  split
  · rfl
  · rfl
  · rename_i slot _
    have other := focus_handle f id h stable slot
    cases c : (onHandle f id h).session.focus slot <;> cases d : h.session.focus slot <;>
      simp [c, d] at other
    · rfl
    simp only [other]

omit stable in
/-- For every statement and plan, recording preparation metadata with
{name}`SqliteHandle.prepared` commutes with applying {name}`onHandle`. -/
private theorem prepared_handle (plan : SchemaPlan) :
    (onHandle f id h).prepared sql plan = onHandle f id (h.prepared sql plan) := by
  unfold SqliteHandle.prepared
  split <;> split <;> rfl

omit stable in
/-- Recording preparation metadata with {name}`SqliteHandle.prepared`
preserves the live databases for every statement and plan. -/
private theorem prepared_catalog (plan : SchemaPlan) :
    (h.prepared sql plan).session.state.database = h.session.state.database := by
  unfold SqliteHandle.prepared
  split <;> split <;> rfl

/-- Under {name}`StableCatalog`, applying {name}`onHandle` after preparation
preserves the file access requests for every statement and plan. -/
private theorem requests_handle (plan : SchemaPlan) :
    plan.requests (onHandle f id (h.prepared sql plan)) sql = plan.requests (h.prepared sql plan) sql := by
  simp only [SchemaPlan.requests, onHandle, onConnection, prepared_catalog, stable.live, Option.isSome_map]

omit stable in
/-- Applying {name}`onHandle` leaves schema bindings unchanged. -/
private theorem bindings_handle : (onHandle f id h).bindings = h.bindings := rfl

omit stable in
/-- Applying {name}`onHandle` preserves the current access mode. -/
private theorem access_handle : (onHandle f id h).access = h.access := rfl

/-- For every lookup, identifier and handle satisfying
{name}`StableCatalog`, take any context, SQL, preparation API and peer
locks. If {name}`SqliteHandle.compile` returns a ready handle and program,
compilation after applying {name}`onHandle` returns the transformed ready
handle with the identical program. Failed compilations and missing
catalog agreement impose no condition.
Proof sketch: opening TEMP preserves catalog agreement. The cold load
check is unchanged. Use {name}`prepare_handle` for the plan, then commute
the metadata update and preserve requests and schema dependencies. -/
theorem compile_handle (api : PrepareApi) (peers : List FileAccess) (next : SqliteHandle)
    (p : PreparedSql) (ready : h.compile peers ctx api sql = .ok (.ready next p)) :
    (onHandle f id h).compile peers ctx api sql = .ok (.ready (onHandle f id next) p) := by
  let start := if sql.opensBeforeLoad then h.openTemp else h
  have starts : (if sql.opensBeforeLoad then (onHandle f id h).openTemp else onHandle f id h) =
      onHandle f id start := by unfold start; split <;> rfl
  have same : StableCatalog f id start := by
    unfold start
    split <;> exact ⟨stable.live, stable.saved⟩
  unfold SqliteHandle.compile at ready ⊢
  simp only [starts, bindings_handle, access_handle, prepare_handle f id start ctx sql same,
    prepared_handle, requests_handle f id start sql same]
  generalize eq : (if sql.opensBeforeLoad then h.openTemp else h) = actual at ready
  have exactStart : start = actual := eq
  simp only [exactStart]
  simp only at ready
  split at ready
  · cases ready
  rename_i proceed
  simp only [proceed]
  cases plan : actual.session.prepare ctx sql with
  | error =>
    rw [plan] at ready
    cases ready
  | ok planned =>
    rw [plan] at ready
    simp only [bind, Except.bind] at ready ⊢
    split at ready
    · cases ready
    split
    · contradiction
    cases ready
    rfl

/-- For any system, lookup and live identifier satisfying
{name}`StableCatalog` on its handle, take any statement key or direct
call, context and syntax. If {name}`SqliteSystem.activeProgram` returns a
pair, calling it after {name}`install` yields the same program and
{name}`onHandle` applied to the returned handle. No claim follows for a
missing identifier, absent program or unstable catalogs.
Proof sketch: use {name}`lookup_install` and {name}`locks_install`.
A saved current statement needs no compilation. For a direct call or a
stale statement with a newer API, apply {name}`compile_handle`. Saving
the resulting program commutes with the layout change. -/
theorem activeProgram_install {s : SqliteSystem} {key : Option Int}
    (hit : s.handles.lookup id = some h) {next : SqliteHandle} {p : PreparedSql}
    (active : s.activeProgram id key ctx sql = some (next, p)) :
    (install f s).activeProgram id key ctx sql = some (onHandle f id next, p) := by
  unfold SqliteSystem.activeProgram at active ⊢
  rw [lookup_install, hit]
  rw [hit] at active
  have lock := locks_install f s id h
  cases key with
  | none =>
    cases ready : h.compile (s.locks id h) ctx .v2 sql with
    | error => simp [ready, Except.toOption] at active
    | ok prepared =>
      cases prepared with
      | failed => simp [ready, Except.toOption] at active
      | ready fresh q =>
        simp [ready, Except.toOption] at active
        obtain ⟨rfl, rfl⟩ := active
        simp [lock, compile_handle f id h ctx sql stable _ _ _ _ ready, Except.toOption]
  | some k =>
    have statements : (onHandle f id h).statements = h.statements := rfl
    cases saved : h.statements.lookup k with
    | none => simp [saved] at active
    | some old =>
      have unchanged : old.current (onHandle f id h) = old.current h := by
        simp only [PreparedSql.current, bindings_handle]
      cases current : old.current h with
      | true =>
        simp [saved, current] at active
        obtain ⟨rfl, rfl⟩ := active
        simp [statements, saved, unchanged, current]
      | false =>
        cases api : old.api with
        | v1 =>
          simp [saved, current, api, guard] at active
          contradiction
        | v2 | v3 =>
          cases ready : h.compile (s.locks id h) ctx old.api old.sql with
          | error =>
            simp [api] at ready
            simp [saved, current, api, guard, ready, Except.toOption] at active
          | ok prepared =>
            simp [api] at ready
            cases prepared with
            | failed => simp [saved, current, api, guard, ready, Except.toOption] at active
            | ready fresh q =>
              simp [saved, current, api, guard, ready, Except.toOption] at active
              obtain ⟨rfl, rfl⟩ := active
              simp [statements, saved, unchanged, current, api, guard, lock,
                compile_handle f id h ctx old.sql stable _ _ _ _ ready, Except.toOption]
              rfl

omit stable in
/-- For every system, lookup, identifier, key option, context and statement,
when {name}`SqliteSystem.activeProgram` returns a handle and plan, it returns
the same plan and {name}`onHandle` of that handle after {name}`install`.
A refusal gives no conclusion. Proof sketch: successful preparation implies
a live handle. {name}`stableCatalog` supplies both catalog equalities for
{name}`activeProgram_install`. -/
theorem active_installed {s : SqliteSystem} {key : Option Int}
    {next : SqliteHandle} {p : PreparedSql}
    (active : s.activeProgram id key ctx sql = some (next, p)) :
    (install f s).activeProgram id key ctx sql = some (onHandle f id next, p) := by
  cases hit : s.handles.lookup id with
  | none => simp [SqliteSystem.activeProgram, hit] at active
  | some original =>
    exact activeProgram_install f id original ctx sql (stableCatalog f id original) hit active

end Belay.Sqlite.Model.LayoutAssignment
