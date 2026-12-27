module

public import Belay.Sqlite.Model.Execution.State.System

set_option doc.verso true

/-! Compare the finite part of two single-connection systems so that
proofs need only supply equality of their clock functions. -/

namespace Belay.Sqlite.Model

deriving instance DecidableEq for OpenSchema

public section

namespace SqliteSystem

/-- Check whether two systems can share a context once their clocks agree.
Require identical file lists, one handle each at the same ID, no prepared
statements, equal schema bindings and equal session data except for the
clock. For example, a counter difference fails this check even when every
table matches. Compare the systems directly in proofs outside this shape. -/
def sameContext (a b : SqliteSystem) : Bool :=
  match a.handles, b.handles with
  | [(i, h)], [(j, k)] =>
    let x := h.session
    let y := k.session
    h.statements.isEmpty && k.statements.isEmpty &&
      decide (i = j ∧ h.bindings = k.bindings ∧
        x.foreignKeys = y.foreignKeys ∧ x.recursiveTriggers = y.recursiveTriggers ∧
        x.state.counters = y.state.counters ∧ x.state.schemaChanged = y.state.schemaChanged ∧
        x.state.triggers = y.state.triggers ∧ x.state.snapshot = y.state.snapshot ∧
        x.state.database = y.state.database ∧ a.files = b.files)
  | _, _ => false

end SqliteSystem
end
end Belay.Sqlite.Model
