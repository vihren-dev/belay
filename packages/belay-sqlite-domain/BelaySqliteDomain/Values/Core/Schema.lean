module

public section

set_option doc.verso true

/-! Schema identities in a single connection. -/

namespace Belay.Sqlite.Model

/-- A database slot in one connection. Use {lit}`main` for the
persistent database. Two slots can refer to the same file. -/
inductive SchemaId where
  /-- The database selected when the connection opened. -/
  | main
  /-- The private temporary database, even before its first use. -/
  | temp
  /-- A separate open, identified by a fresh number within this connection. -/
  | attached (slot : Nat)
  deriving Repr, DecidableEq

/-- Which image a source reads. Use {lit}`current` for ordinary SQL. -/
inductive Origin where
  /-- The connection's current view of the slot. -/
  | current (schema : SchemaId)
  /-- A slot of the initial state in a two-state observation. -/
  | initial (schema : SchemaId)
  deriving Repr, DecidableEq

/-- A resolved read in one catalog version. For example, position zero in MAIN
and position zero in TEMP refer to separate objects. -/
structure ObjectRef where
  /-- The database slot and observation time. -/
  origin : Origin
  /-- The object's index in that catalog. Resolve it again after structural changes. -/
  position : Nat
  deriving Repr, DecidableEq

/-- A write target in the current state. An initial image cannot be a target. -/
structure TableRef where
  /-- The slot that owns the table. -/
  schema : SchemaId
  /-- The index of the table in the current catalog of that slot. -/
  position : Nat
  deriving Repr, DecidableEq

end Belay.Sqlite.Model
