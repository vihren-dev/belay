module

public import Belay.Sqlite.Exploration.State
import all Belay.Sqlite.Exploration.State

public section

set_option doc.verso true

/-! Inspect one connection in all compatible initial or successor systems.
Comparing a field narrows only the returned state. -/

namespace Belay.Sqlite.Exploration

open Belay.Sqlite.Model Belay.Core.Symbolic

/-- Return the current verdicts separately from completeness of the
matching systems available for subsequent checks. -/
structure CheckResult where
  /-- Continue the recorded history with these matching states. -/
  next : State
  /-- Membership of the supplied observation. -/
  conformance : Conformance
  /-- Diversity before filtering by the supplied observation. -/
  uniqueness : Uniqueness
  /-- Coverage of current observations and matching successors. -/
  coverage : Coverage
  /-- Earliest unresolved restriction and any new reasons. -/
  gaps : List Gap

/-- Reserve the identity in this branch of an immutable interaction.
Retrying on the same input state can reuse the same caller identity. -/
private def State.reserve (s : State) (operation : Option Nat) :
    Except ExplorationError (Core.Effects.RequestScope × Core.Effects.RequestRoots) :=
  match operation with
  | none => .ok s.roots.automatic
  | some id => match s.roots.supplied id with
    | some fresh => .ok fresh
    | none => .error (.repeatedOperation id)

/-- Compare an observation of one handle. Supply a projection returning
{name}`none` for unknown data. For example, {lean}`fun h : Option ConnectionObservation =>
h.map (·.autocommit)` only requires a known handle. The optional limit
bounds retained systems after computing the current verdicts. -/
def State.checkInspection [DecidableEq α] (s : State) (handle : Int)
    (read : RowFrontier.Inspection α) (wanted : α) (operation : Option Nat := none)
    (maxCandidates : Option Nat := none) : Except ExplorationError CheckResult :=
  match s.reserve operation with
  | .error err => .error err
  | .ok (_, roots) =>
    let r := s.frontier.inspect handle read wanted maxCandidates
    let missing := if s.frontier.slots.isEmpty then
        [Gap.mk .missingState operation s!"No state remains for handle {handle}. Retry from a compatible prefix."]
      else if s.frontier.complete && !r.coverage.observations then
        [Gap.mk .missingInput operation s!"Handle {handle} or its field is unknown. Supply the missing connection data."]
      else []
    let lost := if r.coverage.observations && !r.coverage.successors then
        [Gap.mk .searchLimit operation s!"Inspection of handle {handle} lost matches. Increase the matching state limit."]
      else []
    let gaps := s.firstGap.toList ++ missing ++ lost
    .ok {
      next := ⟨r.next, roots, gaps.head?⟩
      conformance := r.evidence.conformance r.coverage
      uniqueness := r.evidence.uniqueness r.coverage
      coverage := r.coverage
      gaps }

end Belay.Sqlite.Exploration
