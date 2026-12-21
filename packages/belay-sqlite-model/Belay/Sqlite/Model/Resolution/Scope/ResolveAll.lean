module

public import Belay.Sqlite.Model.Resolution.Scope.Traced

public section

set_option doc.verso true

/-! Resolve a list in order and stop at the first issue, with and without the name trace. The traced
forms keep the occurrences of every item that ran, including the failing one. -/

namespace Belay.Sqlite.Model

/-- Resolve the items in order from a starting position, and stop at the first issue. -/
def resolveAllFrom (resolveOne : Nat → α → Except ε β) (start : Nat) :
    List α → Except ε (List β)
  | [] => .ok []
  | item :: rest => do
    let value ← resolveOne start item
    let values ← resolveAllFrom resolveOne (start + 1) rest
    return value :: values

/-- Resolve a list in order from position zero, and stop at the first issue. -/
def resolveAll (resolveOne : Nat → α → Except ε β) (items : List α) : Except ε (List β) :=
  resolveAllFrom resolveOne 0 items

/-- The traced form of {name}`resolveAllFrom`: resolve the items in order from a starting position,
and stop at the first issue; the trace holds the occurrences of the items up to the failing one. -/
def resolveAllFromTraced (resolveOne : Nat → α → Traced ε β) (start : Nat) :
    List α → Traced ε (List β)
  | [] => pure []
  | item :: rest => do
    let value ← resolveOne start item
    let values ← resolveAllFromTraced resolveOne (start + 1) rest
    return value :: values

/-- The traced form of {name}`resolveAll`: resolve a list in order from position zero. -/
def resolveAllTraced (resolveOne : Nat → α → Traced ε β) (items : List α) : Traced ε (List β) :=
  resolveAllFromTraced resolveOne 0 items

end Belay.Sqlite.Model
