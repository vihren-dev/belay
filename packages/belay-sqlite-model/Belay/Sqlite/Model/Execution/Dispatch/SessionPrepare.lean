module

public import Belay.Sqlite.Model.Execution.Dispatch.SessionJournal
import Belay.Sqlite.Model.Catalog.Exec -- shake: keep
import Belay.Sqlite.Model.Resolution.Exec -- shake: keep

public section

set_option doc.verso true

/-! Preparation is observable even when the caller never steps the statement. -/

namespace Belay.Sqlite.Model

/-- A prepare error retains the handle after any transient schema work.
A model restriction instead stops before predicting a handle. -/
inductive Preparation where
  /-- The SQL is ready for its first or next execution. -/
  | ready (handle : SqliteHandle) (statement : PreparedSql)
  /-- SQLite returned a primary error code without a statement. -/
  | failed (handle : SqliteHandle) (code : Nat)

/-- Statements that ask SQLite to load schema definitions, even when
their compiled program has no read transaction, as with SELECT 1. -/
def Syntax.Statement.loadsCatalog : Syntax.Statement → Bool
  | .begin .. | .commit | .rollback | .pragma (.setting ..) _ => false
  | .pragma .. | .insert .. | .update .. | .delete .. | .insertSelect .. | .select ..
  | .createTableAs .. | .createTable .. | .createView .. | .createIndex .. | .createTrigger .. | .dropIndex ..
  | .dropTable .. | .dropView .. | .dropTrigger .. | .addColumn .. | .dropColumn ..
  | .renameTable .. | .renameColumn .. => true

/-- An explicitly qualified TEMP pragma opens the private pager
before the load of MAIN can fail. -/
def Syntax.Statement.opensBeforeLoad : Syntax.Statement → Bool
  | .pragma _ (some name) => name.sameName Schemas.tempName
  | .begin .. | .commit | .rollback | .pragma _ none | .insert .. | .update .. | .delete .. | .insertSelect .. | .select ..
  | .createTableAs .. | .createTable .. | .createView .. | .createIndex .. | .createTrigger .. | .dropIndex ..
  | .dropTable .. | .dropView .. | .dropTrigger .. | .addColumn .. | .dropColumn ..
  | .renameTable .. | .renameColumn .. => false

/-- Successful compilation of a TEMP definition or an ALTER that
rewrites TEMP opens its pager. A table opens it before column checks. -/
def SchemaPlan.opensTemp (p : SchemaPlan) (sql : Syntax.Statement) : Bool :=
  match sql with
  | .createTableAs .. | .createTable .. | .createView .. => p.slot == .temp
  | .pragma (.check ..) none => true
  | .begin .. | .commit | .rollback | .pragma .. | .insert .. | .update .. | .delete .. | .insertSelect .. | .select ..
  | .createIndex .. | .createTrigger .. | .dropIndex ..
  | .dropTable .. | .dropView .. | .dropTrigger .. | .addColumn .. | .dropColumn ..
  | .renameTable .. | .renameColumn .. =>
    (p.statement matches .rewrite .. | .dropColumn ..) ||
      (p.slot == .temp && p.statement.changesSchema)

/-- Keep a saved program only while every dependency still has the
generation seen at compilation. TEMP edits also expire unqualified
references that originally resolved to MAIN. -/
def PreparedSql.current (p : PreparedSql) (h : SqliteHandle) : Bool :=
  !p.expired && p.dependencies.all fun (slot, version) =>
    (h.bindings.get slot).any (·.version == version)

namespace SqliteHandle

/-- Replace a saved statement after automatic recompilation. -/
def save (h : SqliteHandle) (key : Int) (p : PreparedSql) : SqliteHandle :=
  { h with statements := (key, p) :: h.statements.filter (·.1 != key) }

/-- Set the sticky opening flag without starting a TEMP transaction. -/
def openTemp (h : SqliteHandle) : SqliteHandle :=
  { h with bindings := h.bindings.setTemp { h.bindings.temp with opened := true, loaded := true } }

/-- Record cached definitions, RETURNING hash effects and PRAGMA
settings. SQLite applies supported setting assignments at preparation. -/
def prepared (h : SqliteHandle) (sql : Syntax.Statement) (plan : SchemaPlan) : SqliteHandle :=
  let opened := if plan.opensTemp sql then h.openTemp else h
  let main := { opened.bindings.main with loaded := h.bindings.main.loaded || sql.loadsCatalog }
  let session := { h.session with state := { h.session.state with triggers := some plan.bindings } }
  let next := { opened with session, bindings := opened.bindings.setMain main }
  if plan.statement matches .setting .. then
    { next.expire with session := { session with
        foreignKeys := plan.after.foreignKeys, recursiveTriggers := plan.after.recursiveTriggers } }
  else next

/-- A cold load takes a transient read lock. A cached schema does
not need that lock. The transaction opcodes run separately at step. -/
def compile (h : SqliteHandle) (peers : List FileAccess) (context : ResolveContext)
    (api : PrepareApi) (sql : Syntax.Statement) : Except String Preparation := do
  let start := if sql.opensBeforeLoad then h.openTemp else h
  if sql.loadsCatalog && !start.bindings.main.loaded && h.access == .unlocked &&
      peers.any (fun lock => lock == .pending || lock == .exclusive) then
    return .failed start 5
  let plan ← start.session.prepare context sql
  let next := start.prepared sql plan
  if let .prepareError err := plan.statement then return .failed next (ExecutionError.prepare err).primaryCode
  let wanted := plan.requests next sql
  let dependencies := next.bindings.slots.filterMap fun (slot, b) =>
    if (plan.statement matches .begin) then none
    else if (wanted.get slot).any (· != .unlocked) || slot == .temp then some (slot, b.version)
    else none
  return .ready next { sql, api, plan, wanted, dependencies }

end SqliteHandle

namespace SqliteSystem

/-- Compile under a fresh statement key. Return the connection after
preparation even on a primary SQLite error, in which case there is
no saved statement. Only a model restriction fails the outer result. -/
def prepareResult (s : SqliteSystem) (id key : Int) (context : ResolveContext)
    (api : PrepareApi) (sql : Syntax.Statement) : Except String (SqliteSystem × Option Nat) := do
  let some h := s.handles.lookup id | throw s!"Unknown connection {id}. Open it before preparing SQL."
  if (h.statements.lookup key).isSome then throw s!"Statement {key} is live. Choose a fresh key."
  match ← h.compile (s.locks id h) context api sql with
  | .ready next p => return (s.putHandle id (next.save key p), none)
  | .failed next code => return (s.putHandle id next, some code)

/-- Prepare one statement and retain it under a fresh caller-selected
key. For a failed SQL prepare, use the direct call to observe its error. -/
def prepareSql (s : SqliteSystem) (id key : Int) (context : ResolveContext)
    (api : PrepareApi) (sql : Syntax.Statement) : Except String SqliteSystem := do
  let (next, failure) ← s.prepareResult id key context api sql
  match failure with
  | none => return next
  | some code => throw s!"Statement {key} on connection {id} failed preparation with code {code}. Use runSession to observe the SQL error."

/-- Dispose of an idle statement. Its preparation effects survive. -/
def finalizeSql (s : SqliteSystem) (id key : Int) : Except String SqliteSystem := do
  let some h := s.handles.lookup id | throw s!"Unknown connection {id}. Finalize before closing."
  unless (h.statements.lookup key).isSome do throw s!"Unknown statement {key}. Finalize a live statement."
  return s.putHandle id { h with statements := h.statements.filter (·.1 != key) }

end SqliteSystem
end Belay.Sqlite.Model
