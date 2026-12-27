module

public import Belay.Sqlite.Model.Execution.Dispatch.ConnectionObservation
public import Belay.Sqlite.Model.Execution.Dispatch.RowFrontier

public section

set_option doc.verso true

/-! Inspect a connection without expanding any row assignment.
An unknown field yields a gap only when requested. -/

namespace Belay.Sqlite.Model.RowFrontier

open Belay.Core.Symbolic

/-- Select fields from a handle observation. Use an outer {name}`none`
for unavailable evidence, and a projected value to report absence of
a particular handle when that is itself observable. -/
abbrev Inspection (α : Type) := Option ConnectionObservation → Option α

/-- Pair a known response with its own unchanged system. An unknown
response contributes no witness. -/
def inspected (id : Int) (read : Inspection α) (c : RowCandidate) : List (α × RowCandidate) :=
  ((read (c.system.inspect id)).map fun a => (a, c)).toList

/-- Select compatible slots using one handle inspection per candidate.
Coverage requires that the requested fields were available everywhere.
A projection can read just one field or several fields together. -/
def inspect [DecidableEq α] (front : RowFrontier) (id : Int)
    (read : Inspection α) (wanted : α) (limit : Option Nat) : Result α :=
  let pieces := front.slots.map (inspected id read)
  let acc := Selection.collect wanted pieces.flatten limit
  let full := pieces.all fun xs => !xs.isEmpty
  let flags := acc.coverage (Coverage.after ⟨full, full⟩ front.complete)
  let current := { flags with observations := !front.slots.isEmpty && flags.observations }
  ⟨[], acc.evidence, current, ⟨acc.retained, flags.successors⟩⟩

end Belay.Sqlite.Model.RowFrontier
