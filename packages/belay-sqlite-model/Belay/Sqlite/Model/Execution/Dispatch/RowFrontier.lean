module

public import Belay.Sqlite.Model.Execution.Dispatch.ProjectedSearch

public section

set_option doc.verso true

/-! Carry the matching states and their coverage between calls.
Keep the actual searches available to the caller for diagnostics. -/

namespace Belay.Sqlite.Model

open Belay.Core.Symbolic

/-- Represent all connections together in each slot. A lost alternative
restricts later conclusions even if a subsequent search is exhaustive. -/
structure RowFrontier where
  /-- Compatible systems in compact form. -/
  slots : List RowCandidate
  /-- Whether the slots cover every compatible system. -/
  complete : Bool

namespace RowFrontier

/-- Start from a supplied set of possible initial systems. This says
nothing about any history before the supplied starting point. -/
def start (systems : List SqliteSystem) : RowFrontier :=
  ⟨systems.map fun s => { system := s }, true⟩

/-- Return both the evidence used for the current verdict and the
new frontier for the next operation. -/
structure Result (β : Type) where
  /-- Per-slot results in input order for gap and work reporting. -/
  searches : List RowSearch
  /-- Observations before restriction to the recorded answer. -/
  evidence : Evidence β
  /-- Observation coverage for this call and state coverage afterwards. -/
  coverage : Coverage
  /-- Keep only successors paired with the requested observation. -/
  next : RowFrontier

/-- Compare already scheduled searches with a shared retention
allowance. Callers must justify the input correspondence separately. -/
def compareResults [DecidableEq α] [DecidableEq β] (front : RowFrontier)
    (results : List RowSearch) (p : ReplyProjection α β)
    (stop : Option Nat) (wanted : β) (limit : Option Nat) : Result β :=
  let acc := RowSearch.select results p stop wanted limit
  let full := results.all RowSearch.covered
  let flags := acc.coverage (Coverage.after ⟨full, full⟩ front.complete)
  let current := { flags with observations := !front.slots.isEmpty && flags.observations }
  ⟨results, acc.evidence, current, ⟨acc.retained, flags.successors⟩⟩

/-- Evaluate each retained candidate once. Share the storage allowance
across the operation. For an empty input, withhold observation coverage
so the absence of a consistent prefix cannot imply a forbidden reply. -/
def check [DecidableEq α] [DecidableEq β] (front : RowFrontier)
    (search : RowCandidate → RowSearch) (p : ReplyProjection α β)
    (stop : Option Nat) (wanted : β) (limit : Option Nat) : Result β :=
  front.compareResults (front.slots.map search) p stop wanted limit

end RowFrontier
end Belay.Sqlite.Model
