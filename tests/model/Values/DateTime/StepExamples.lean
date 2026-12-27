import Belay.Sqlite.Model

set_option doc.verso true

/-! Check StepClock.once, demand and advance across skipped and active
steps. Check DateFunction.demands on evaluated SQL arguments. -/

namespace Belay.Sqlite.Model.StepClock.Examples
open Belay.Core.Effects

/-- Supply the given value to every permitting request to test reuse
when the source changes. -/
private def input (value : Int) : Source := fun q =>
  if h : q.kind.permits value then some ⟨value, h⟩ else none

/-- A skipped first step, first use at step one, then reuse and a
different, row-dependent read at step two. -/
private def sample : Except RequestId (Int × Int × Int) := do
  let s : StepClock Int := start RequestRoots.empty.automatic.1
  let (a, t) ← s.advance.once [7] (·.demand (input 100))
  let (b, u) ← t.advance.once [7] (·.demand (fun _ => none))
  let (c, _) ← u.demand (input 200)
  return (a, b, c)

#guard sample matches .ok (100, 100, 200)

/-- A second call in one step sees the first reading even if the source changes. -/
private def calls : Except RequestId Bool := do
  let s : StepClock Value := start RequestRoots.empty.automatic.1
  let (a,t) ← s.date (input 210866760000000) .unixepoch []
  let (b,_) ← t.date (input 210866760010000) .unixepoch []
  return a == .integer 0 && b == a

#guard calls matches .ok true
#guard (start (α := Value) RequestRoots.empty.automatic.1).date (fun _ => none)
  .unixepoch [] matches .error _
#guard (start (α := Value) RequestRoots.empty.automatic.1).date (fun _ => none)
  .unixepoch [.integer 2440588] matches .ok (.integer 43200, _)

end Belay.Sqlite.Model.StepClock.Examples

open Belay.Sqlite.Model.Resolved

#guard !DateFunction.strftime.demands []
#guard !DateFunction.strftime.demands [.null, .text [110,111,119]]
#guard DateFunction.strftime.demands [.text []]
#guard DateFunction.unixepoch.demands [.text [110,111,119]]
#guard !DateFunction.unixepoch.demands [.integer 2451545]
#guard DateFunction.date.demands []
