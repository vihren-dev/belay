module

public import Belay.Sqlite.Model.Execution.Dispatch.RowRestore
import Belay.Sqlite.Model.Resolution.Exec -- shake: keep

public section

set_option doc.verso true

/-! A transaction can discard a physical image but cannot undo evidence
already observed by a caller. Keep the same pins across its boundaries. -/

namespace Belay.Sqlite.Model

/-- BEGIN saves each live location owned by this connection. The saved
and live images use a single assignment during the transaction. -/
def RowGroup.saveLocations (g : RowGroup) (id : Int) : RowGroup :=
  let saved := g.locations.filterMap fun loc => do
    let .live owner slot := loc.image | none
    guard (owner == id)
    return { loc with image := .saved id slot }
  { g with locations := saved ++ g.locations }

/-- ROLLBACK replaces just this handle's live locations by the saved
locations. A table created since BEGIN disappears from that handle. -/
def RowGroup.rollbackLocations (g : RowGroup) (id : Int) : RowGroup :=
  let locations := g.locations.filterMap fun loc => match loc.image with
    | .live owner _ => if owner == id then none else some loc
    | .saved owner slot => if owner == id then some { loc with image := .live id slot } else some loc
    | .file _ => some loc
  { g with locations }

/-- COMMIT releases this handle's snapshots. Publish a new MAIN copy to
the same images as the session journal. If any earlier MAIN copy vanished
inside the transaction, defer to concrete execution. -/
def RowGroup.commitLocations (g : RowGroup) (s : SqliteSystem) (id : Int)
    (after : SqliteHandle) : Option RowGroup := do
  let live := g.locations.filter (·.image == .live id .main)
  guard (g.locations.all fun loc => loc.image != .saved id .main ||
    live.any fun l => l.name.sameName loc.name)
  let mut locations := g.locations.filter fun loc => match loc.image with
    | .saved owner _ => owner != id
    | .live .. | .file .. => true
  for loc in live do
    if !g.locations.any (fun l => l.image == .saved id .main && l.name.sameName loc.name) then
      for copy in s.copyLocations id after .main loc.name do
        if !locations.any (fun l => l.image == copy.image && l.name.sameName copy.name) then
          locations := copy :: locations
  return { g with locations }

/-- Follow a successful transaction boundary. Verify that every retained
location still has the expected witness. Busy and error paths use the
ordinary evaluator with the original group. -/
def RowGroup.transaction (g : RowGroup) (s : SqliteSystem) (id : Int) (h : SqliteHandle)
    (stmt : Resolved.Statement) (next : SqliteSystem) : Option RowGroup := do
  let after ← next.handles.lookup id
  let saved := h.session.state.snapshot.isSome
  let active := after.session.state.snapshot.isSome
  let changed ← match stmt with
    | .begin => do guard (!saved && active); pure (g.saveLocations id)
    | .rollback => do guard (saved && !active); pure (g.rollbackLocations id)
    | .commit => do guard (saved && !active); g.commitLocations s id after
    | .createView .. | .createTable .. | .createTableAs .. | .createIndex .. | .createTrigger ..
    | .addColumn .. | .drop .. | .rewrite .. | .dropColumn .. | .insert .. | .update .. | .upsert ..
    | .insertSelect .. | .delete .. | .prepareError .. | .query .. | .setting .. => none
  guard (g.assignment.replaceWitness g.assignment changed.locations next).isSome
  return changed

end Belay.Sqlite.Model
