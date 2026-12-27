module

public import Belay.Sqlite.Model.Execution.Dispatch.JointReply

public section

set_option doc.verso true

/-! Advance a frontier using both SQL fields and a connection probe. -/

namespace Belay.Sqlite.Model.RowFrontier
open Belay.Core.Symbolic

/-- Check both fields as one observation. Count distinct pairs before
filtering. Keep only the successors that produced the entire observation.
Unknown requested fields lose coverage. -/
def checkJoint [DecidableEq α] [DecidableEq β] [DecidableEq δ] (front : RowFrontier)
    (search : RowCandidate → RowSearch) (p : ReplyProjection α β)
    (stop : Option Nat) (wanted : β × δ) (limit : Option Nat)
    (id : Int) (read : Inspection δ) : Result (β × δ) :=
  let results := front.slots.map search
  let pairs := results.flatMap fun r => r.joint p stop wanted.1 id read
  let acc := Selection.collect wanted pairs limit
  let full := results.all fun r => r.jointCovered id read
  let flags := acc.coverage (Coverage.after ⟨full, full⟩ front.complete)
  let current := { flags with observations := !front.slots.isEmpty && flags.observations }
  ⟨results, acc.evidence, current, ⟨acc.retained, flags.successors⟩⟩

end Belay.Sqlite.Model.RowFrontier
