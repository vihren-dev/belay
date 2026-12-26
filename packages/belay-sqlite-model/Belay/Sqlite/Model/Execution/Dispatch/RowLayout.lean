module

public import Belay.Sqlite.Model.Execution.Dispatch.RowWitness
public import Belay.Sqlite.Model.Execution.Dispatch.SessionJournal

public section

set_option doc.verso true

/-! A row assignment can occur in more than one database image. A point
read constrains all copies, including those retained for rollback. -/

namespace Belay.Sqlite.Model

/-- Identify one database image. A handle may have a private transaction
even when the file is shared with another handle. -/
inductive RowImage where
  /-- A durable committed file, including after the last handle closes. -/
  | file (path : String)
  /-- A connection's visible schema. -/
  | live (id : Int) (slot : SchemaId)
  /-- The schema that a rollback would restore. -/
  | saved (id : Int) (slot : SchemaId)
  deriving DecidableEq

/-- One table carrying the assignment. Resolve its position again on
each use because dropping another table can shift catalog positions. -/
structure RowLocation where
  /-- The exact image that holds this copy. -/
  image : RowImage
  /-- The catalog name in that image. -/
  name : Identifier

/-- Change one image without executing SQL, moving locks or notifying
peers. Failure to locate a required image prevents reconstruction. -/
def RowImage.modify (image : RowImage) (s : SqliteSystem)
    (change : Database → Option Database) : Option SqliteSystem := do
  let update := fun (schemas : Schemas Database) (slot : SchemaId) => do
    let db ← schemas.get slot
    schemas.replace slot (← change db)
  match image with
  | .file path => return s.store path (← change (← s.committed path))
  | .live id slot | .saved id slot =>
    let h ← s.handles.lookup id
    let state := h.session.state
    let next ← if image matches .saved .. then do
      let db ← update (← state.snapshot) slot
      pure { state with snapshot := some db }
    else do
      let db ← update state.database slot
      pure { state with database := db }
    return s.putHandle id { h with session := { h.session with state := next } }

/-- Replace the same witness in every listed image. Refuse stale locations
or unexpected changes to the old rows. No partial reconstruction escapes. -/
def RowAssignment.replaceWitness (before after : RowAssignment)
    (locations : List RowLocation) (s : SqliteSystem) : Option SqliteSystem :=
  let old := before.witness
  let rows := after.witness
  locations.foldlM (fun sys loc => loc.image.modify sys fun db => do
    let (position, _) ← db.catalog.findTable loc.name
    let table ← db.table position
    guard (table.rows == old)
    return db.setRows position rows) s

end Belay.Sqlite.Model
