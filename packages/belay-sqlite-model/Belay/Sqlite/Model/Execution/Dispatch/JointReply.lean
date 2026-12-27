module

public import Belay.Sqlite.Model.Execution.Dispatch.InspectFrontier

public section

set_option doc.verso true

/-! Pair each SQL observation with fields inspected on the very
system that produced it. Never fill missing fields from another run. -/

namespace Belay.Sqlite.Model.RowSearch

open Belay.Core.Symbolic

variable {α β δ : Type}

/-- Attach one known field to each example for a particular execution.
An absent reading cannot support a joint witness. -/
def jointPair [DecidableEq α] (p : ReplyProjection α β)
    (stop : Option Nat) (wanted : β) (id : Int) (read : RowFrontier.Inspection δ)
    (pair : Output × RowCandidate) : List ((β × δ) × RowCandidate) :=
  match read (pair.2.system.inspect id) with
  | none => []
  | some field => (p.examples stop wanted pair.2 pair.1).map fun z => ((z.1, field), z.2)

/-- Join each projected example to the requested fields of its own
successor. Omit a missing reading and report the gap through
{name}`RowSearch` coverage. -/
def joint [DecidableEq α] (r : RowSearch) (p : ReplyProjection α β)
    (stop : Option Nat) (wanted : β) (id : Int) (read : RowFrontier.Inspection δ) :
    List ((β × δ) × RowCandidate) :=
  r.replies.flatMap (jointPair p stop wanted id read)

/-- Require both a covered statement and a known inspection for
each returned successor. Empty results still need a gap-free search. -/
def jointCovered (r : RowSearch) (id : Int) (read : RowFrontier.Inspection δ) : Bool :=
  r.covered && r.replies.all fun pair => (read (pair.2.system.inspect id)).isSome

end Belay.Sqlite.Model.RowSearch
