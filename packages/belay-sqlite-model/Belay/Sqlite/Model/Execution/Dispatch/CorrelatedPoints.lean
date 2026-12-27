module

public import Belay.Sqlite.Model.Execution.Dispatch.QueryFootprint
public import Belay.Sqlite.Model.Execution.Dispatch.RowReads
import Belay.Sqlite.Model.Resolution.Exec
import Belay.Sqlite.Model.Query.Exec

public section

set_option doc.verso true

/-! Eligibility for copying a single keyed projection across unresolved layouts. -/

namespace Belay.Sqlite.Model

/-- Select the read to classify with {name}`RowGroup.readKey`. A plain
INSERT SELECT can copy a single keyed projection into a concrete target.
Exclude indirect writes, transaction rollback and any unresolved target
image, including a file or a peer. Only the classifier uses this projection.
The ordinary evaluator executes the original statement on each pinned input. -/
def SchemaPlan.pointRead? (plan : SchemaPlan) (id : Int) (h : SqliteHandle)
    (s : SqliteSystem) (groups : List RowGroup) : Option SchemaPlan := do
  guard (!plan.checkAll)
  if plan.statement matches .query .. then return plan
  let .insertSelect pos cells query [] [] none [] rules := plan.statement | none
  guard (h.session.state.snapshot.isNone && rules.all (fun r => r.programs.isEmpty && !r.keys))
  guard (cells.all (· matches .source _ | .record _))
  let [{ source := .rowidTable _, .. }] := query.sources | none
  let target ← plan.scanLocation id h pos
  guard (target.image == .live id plan.slot)
  let targets := s.copyLocations id h plan.slot target.name
  guard (((Footprint.known (targets.map .layout) []).checked s).avoids groups)
  return { plan with statement := .query query [] }

end Belay.Sqlite.Model
