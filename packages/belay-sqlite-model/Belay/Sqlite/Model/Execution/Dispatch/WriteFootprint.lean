module

public import Belay.Sqlite.Model.Execution.Dispatch.QueryFootprint
public import Belay.Sqlite.Model.Execution.Dispatch.DelayedCopy
import Belay.Sqlite.Model.Mutation.Exec

public section

set_option doc.verso true

/-! Lift a single-target write from resolved positions to visible images. -/

namespace Belay.Sqlite.Model

/-- Require the full old target, every nested scan and all images to
which a successful write can publish. Reject nonlocal targets, private
catalog edits and unsupported reads. For example, a MAIN write outside
a transaction can reach a peer through its file. -/
def SchemaPlan.writeFootprint (p : SchemaPlan) (id : Int) (h : SqliteHandle)
    (s : SqliteSystem) : Footprint := Id.run do
  if p.checkAll || p.privateEdit.isSome then return .wholeSystem
  let some (pos, deps) := p.statement.plainWrite | return .wholeSystem
  let some db := h.session.state.database.get p.slot | return .wholeSystem
  if pos >= db.catalog.length then return .wholeSystem
  let some target := p.scanLocation id h pos | return .wholeSystem
  let some reads := deps.mapM (fun
      | .current i => ReadRequirement.layout <$> p.scanLocation id h i
      | .initial _ | .pragma _ => none) | return .wholeSystem
  return .known (.layout target :: reads) (s.copyLocations id h p.slot target.name)

/-- Read and overwritten locations must both miss every group. Treat
publication as a layout requirement even when no old rows are read
from the receiving image. Unknown footprints never pass. -/
def Footprint.clears (fp : Footprint) (groups : List RowGroup) : Bool :=
  match fp with
  | .wholeSystem => false
  | .known reads writes =>
    (Footprint.known (reads ++ writes.map ReadRequirement.layout) []).avoids groups

end Belay.Sqlite.Model
