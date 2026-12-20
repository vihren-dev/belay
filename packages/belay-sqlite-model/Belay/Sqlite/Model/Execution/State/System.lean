module

public import Belay.Sqlite.Model.Execution.State.Connection
public import Belay.Sqlite.Model.Values.Exec

public section

set_option doc.verso true

/-! File identities and connection identities have different lifetimes. An ordinary private
memory database has no file identity. The caller supplies one stable key per file. -/

namespace Belay.Sqlite.Model

/-- A live handle. Use {lean}`(none : Option String)` for a new private memory database. -/
structure SqliteHandle where
  /-- The identity of the file, if it has one. -/
  file : Option String
  /-- Connection-local settings, counters and transaction view. -/
  current : Connection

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
    throw "File in use. Close its connections before replacing it."
  return s.store file db

/-- Read the state visible to a handle. A closed handle gives no view. -/
def connection (s : SqliteSystem) (id : Int) : Option Connection :=
  (s.handles.lookup id).map SqliteHandle.current

/-- Insert an idle connection with a known initial image. Duplicate IDs are invalid. -/
def restore (s : SqliteSystem) (id : Int) (file : Option String) (conn : Connection) :
    Except String SqliteSystem := do
  if (s.handles.lookup id).isSome then throw "Handle in use. Supply a distinct connection ID."
  if conn.state.snapshot.isSome then throw "Transaction in progress. Supply an idle connection."
  let base ← match file with
    | none => pure s
    | some key => do
      if (s.committed key).any (· != conn.state.database) then
        throw "Conflicting file images. Supply the same committed database for all handles."
      s.seed key conn.state.database
  return { base with handles := (id, ⟨file, conn⟩) :: base.handles }

/-- Open the named file, or allocate private memory for {lean}`(none : Option String)`.
A new connection starts with zero counters and the default settings. -/
def openConnection (s : SqliteSystem) (id : Int) (file : Option String) : Except String SqliteSystem :=
  let db := (file.bind s.committed).getD {}
  s.restore id file { state := { database := db, counters := Counters.newConnection } }

/-- Close a handle. The last committed file image survives. Private data and pending writes
are discarded. -/
def close (s : SqliteSystem) (id : Int) : Except String SqliteSystem := do
  unless (s.handles.lookup id).isSome do throw "Unknown connection. Close a live handle."
  return { s with handles := s.handles.filter (·.1 != id) }

/-- Record a statement successor. Open transactions keep their working database private. -/
def update (s : SqliteSystem) (id : Int) (h : SqliteHandle) (next : Connection) : SqliteSystem :=
  let changed := { s with handles := (id, { h with current := next }) :: s.handles.filter (·.1 != id) }
  match h.file, next.state.snapshot with
  | some file, none => changed.store file next.state.database
  | _, _ => changed

end SqliteSystem
end Belay.Sqlite.Model
