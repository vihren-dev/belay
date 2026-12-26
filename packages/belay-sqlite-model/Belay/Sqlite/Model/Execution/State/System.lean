module

public import Belay.Sqlite.Model.Execution.State.Connection
public import Belay.Sqlite.Model.Execution.State.Prepared
public import Belay.Sqlite.Model.Catalog.Exec -- shake: keep
public import Belay.Sqlite.Model.Values.Exec

public section

set_option doc.verso true

/-! File identities and connection identities have different lifetimes. An ordinary private
memory database has no file identity. The caller supplies one stable key per file. -/

namespace Belay.Sqlite.Model

/-- The backing and lock state belong to an open schema. A private
pager has no shared file key. Its lifetime can exceed a transaction. -/
structure OpenSchema where
  /-- A shared file key, absent for private memory and TEMP. -/
  file : Option String := none
  /-- Whether the pager has opened, even if its schema is empty. -/
  opened : Bool := false
  /-- Whether preparation can consult a cached schema. -/
  loaded : Bool := false
  /-- Access survives through an explicit transaction and a failed commit. -/
  access : FileAccess := .unlocked
  /-- A version changes even if two edits restore identical definitions. -/
  version : Nat := 0
  /-- A catalog change still awaiting COMMIT or ROLLBACK. -/
  edited : Bool := false

/-- One session owns all private images and prepared statements. -/
structure SqliteHandle where
  /-- Visible and saved images, connection settings and counters. -/
  session : SchemaConnection
  /-- Per-slot backing, opening history, locks and invalidation state. -/
  bindings : Schemas OpenSchema
  /-- Idle statements keyed by the caller's handle. Concurrent stepping is outside the profile. -/
  statements : List (Int × PreparedSql) := []

/-- Read the MAIN file identity for the rollback-journal lock table. -/
def SqliteHandle.file (h : SqliteHandle) : Option String := h.bindings.main.file

/-- MAIN access alone participates in interconnection locking in this profile. -/
def SqliteHandle.access (h : SqliteHandle) : FileAccess := h.bindings.main.access

/-- The local MAIN projection for single-database laws and callers. -/
def SqliteHandle.current (h : SqliteHandle) : Connection :=
  let c := h.session
  { state := { database := c.state.database.main, snapshot := c.state.snapshot.map (·.main),
               counters := c.state.counters, clock := c.state.clock },
    foreignKeys := c.foreignKeys, recursiveTriggers := c.recursiveTriggers }

/-- Update only the shared lock. -/
def SqliteHandle.withAccess (h : SqliteHandle) (access : FileAccess) : SqliteHandle :=
  { h with bindings := h.bindings.setMain { h.bindings.main with access } }

/-- Install a main-only local transition while preserving the private
image and any transaction snapshot of that image. -/
def SqliteHandle.withMain (h : SqliteHandle) (next : Connection) : SqliteHandle :=
  let old := h.session.state
  let database := old.database.setMain next.state.database
  let snapshot := next.state.snapshot.map fun db => (old.snapshot.getD old.database).setMain db
  let state := { old with database, snapshot, counters := next.state.counters, clock := next.state.clock }
  { h with session := { state, foreignKeys := next.foreignKeys, recursiveTriggers := next.recursiveTriggers } }

/-- A closed collection of databases and handles. Use {lit}`SqliteSystem.empty` for a fresh
environment. Seed existing files before opening them. A new file starts empty. -/
structure SqliteSystem where
  /-- One committed image per known file, including files with no handles. -/
  files : List (String × Database) := []
  /-- A handle number identifies at most one open connection. -/
  handles : List (Int × SqliteHandle) := []

namespace SqliteSystem

/-- No open connections or stored files. -/
def empty : SqliteSystem := {}

/-- Read a file by identity. A closed file remains available. -/
def committed (s : SqliteSystem) (file : String) : Option Database :=
  s.files.lookup file

/-- Replace a committed image without changing any handle. -/
def store (s : SqliteSystem) (file : String) (db : Database) : SqliteSystem :=
  { s with files := (file, db) :: s.files.filter (·.1 != file) }

/-- Install a file before opening it, or reset it after the last handle closes. -/
def seed (s : SqliteSystem) (file : String) (db : Database) : Except String SqliteSystem := do
  if s.handles.any (·.2.file == some file) then
    throw s!"File {file} is in use. Close its connections before replacing it."
  return s.store file db

/-- Read the state visible to a handle. A closed handle gives no view. -/
def connection (s : SqliteSystem) (id : Int) : Option Connection :=
  (s.handles.lookup id).map SqliteHandle.current

/-- Insert an idle connection with a known initial image. Duplicate IDs are invalid. -/
def restore (s : SqliteSystem) (id : Int) (file : Option String) (conn : Connection)
    (tempOpened mainSchemaLoaded : Bool := false) : Except String SqliteSystem := do
  if (s.handles.lookup id).isSome then throw s!"Handle {id} is in use. Supply a distinct connection ID."
  if conn.state.snapshot.isSome then throw s!"Handle {id} has a transaction in progress. Supply an idle connection."
  let base ← match file with
    | none => pure s
    | some key => do
      if (s.committed key).any (· != conn.state.database) then
        throw s!"Conflicting images for file {key}. Supply the same committed database for all handles."
      pure (s.store key conn.state.database)
  let session : SchemaConnection :=
    { state := { database := Schemas.pair conn.state.database {}, counters := conn.state.counters,
                 clock := conn.state.clock },
      foreignKeys := conn.foreignKeys, recursiveTriggers := conn.recursiveTriggers }
  let bindings := Schemas.pair { file, opened := true, loaded := mainSchemaLoaded : OpenSchema }
    { opened := tempOpened }
  return { base with handles := (id, { session, bindings }) :: base.handles }

/-- Open the named file, or allocate private memory for {lean}`(none : Option String)`.
A new connection starts with zero counters and the default settings. -/
def openConnection (s : SqliteSystem) (id : Int) (file : Option String) : Except String SqliteSystem :=
  let db := (file.bind s.committed).getD {}
  s.restore id file { state := { database := db, counters := Counters.newConnection } }

/-- Close a handle. The last committed file image survives. Private data and pending writes
are discarded. -/
def close (s : SqliteSystem) (id : Int) : Except String SqliteSystem := do
  unless (s.handles.lookup id).isSome do throw s!"Unknown connection {id}. Close a live handle."
  return { s with handles := s.handles.filter (·.1 != id) }

/-- Advance an idle or deferred connection to a newly committed image. Its local
counters and settings survive. A deferred rollback must also see the new image. -/
def refresh (file : String) (db : Database) (h : SqliteHandle) : SqliteHandle :=
  if h.file == some file && h.access == .unlocked then
    let st := h.current.state
    let state := { st with database := db, snapshot := st.snapshot.map fun _ => db }
    h.withMain { h.current with state }
  else h

/-- Record a statement successor. Open transactions keep their working database private.
An idle successor releases all access and publishes its image to unlocked peers. -/
def update (s : SqliteSystem) (id : Int) (h : SqliteHandle) (next : Connection) : SqliteSystem :=
  let peers := s.handles.filter (·.1 != id)
  let idle := next.state.snapshot.isNone
  let self := (id, (h.withMain next).withAccess (if idle then .unlocked else h.access))
  match h.file, next.state.snapshot with
  | some file, none =>
    let others := peers.map fun (i, peer) => (i, refresh file next.state.database peer)
    { s.store file next.state.database with handles := self :: others }
  | _, _ => { s with handles := self :: peers }

/-- Locks held by other connections to this file. Memory handles never share a file. -/
def locks (s : SqliteSystem) (id : Int) (h : SqliteHandle) : List FileAccess :=
  s.handles.filterMap fun (i, peer) =>
    if i != id && h.file.isSome && peer.file == h.file && peer.access != .unlocked then
      some peer.access
    else none

end SqliteSystem
end Belay.Sqlite.Model
