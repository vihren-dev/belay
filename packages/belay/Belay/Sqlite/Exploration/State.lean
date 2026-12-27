module

public import Belay.Sqlite.Model

public section

set_option doc.verso true

/-! Start a SQLite exploration from explicit initial assumptions.
Each alternative describes all connections and files together. -/

namespace Belay.Sqlite.Exploration

open Belay.Sqlite.Model

/-- Distinguish invalid caller input from a modeled SQL error or
a gap in exploration. For example, two handles with the same ID in
one supplied system make initialization ambiguous. -/
inductive ExplorationError where
  /-- The supplied initial assumptions cannot identify a system. -/
  | invalidInitial (message : String)
  /-- A caller attempted to reuse an operation ID within a history. -/
  | repeatedOperation (id : Nat)
  deriving DecidableEq, Repr

/-- Explain why the explorer cannot certify all observations or futures. -/
inductive GapReason where
  /-- The operation needs unsupported semantics. -/
  | unsupported
  /-- No compatible input state was retained. -/
  | missingState
  /-- A requested field or environmental input is unavailable. -/
  | missingInput
  /-- Execution omitted part of the observed interaction. -/
  | incompleteObservation
  /-- The search or retention budget was exhausted. -/
  | searchLimit
  /-- The supplied recovery evidence could not reconstruct a state. -/
  | reconstructionFailure
  deriving DecidableEq, Repr

/-- Identify a coverage loss by reason and optional caller operation ID. -/
structure Gap where
  /-- Stable category for programmatic consumers. -/
  reason : GapReason
  /-- Caller identity, absent for internally numbered operations. -/
  operation : Option Nat
  /-- Human-readable details for the caller. -/
  message : String
  deriving DecidableEq, Repr

/-- Keep the compatible systems after one interaction prefix. Use
{name}`State` values immutably to try different continuations. -/
structure State where
  private mk ::
  /-- Compact alternatives, kept private to protect coverage. -/
  private frontier : RowFrontier
  /-- Invocation identities survive restrictions and rollbacks. -/
  private roots : Core.Effects.RequestRoots
  /-- Retain the earliest unresolved reason for incomplete coverage. -/
  private firstGap : Option Gap

/-- The possible systems represented by this state. A partial search
can omit possibilities. Use the history theorems to reason about
the entire original interaction. -/
def State.denote (s : State) : ND SqliteSystem := s.frontier.denote

/-- Start a private MAIN database on handle zero. Its counters start
at zero, TEMP is empty and the connection has no active transaction. -/
def initialSystem (db : Database) : SqliteSystem :=
  let h : SqliteHandle := {
    session := { state := { database := .pair db {}, counters := .newConnection } }
    bindings := .pair { opened := true } {} }
  { handles := [(0, h)] }

/-- Begin a new history at the supplied database. For example,
{lean}`start {}` starts with no tables. This starting image is an
assumption about the database, independent of how it was created. -/
def start (db : Database) : State :=
  ⟨RowFrontier.start [initialSystem db], .empty, none⟩

/-- Check the identities used for connection, file and statement
lookup and the correspondence of attached database slots. A system
can contain an active transaction. Its counter values, table contents
and prepared plans remain assumptions of the caller. -/
private def validate (s : SqliteSystem) : Except ExplorationError Unit := do
  unless (s.files.map Prod.fst).Nodup do
    throw (.invalidInitial "Duplicate file name in initial systems. Supply one committed image per file.")
  unless (s.handles.map Prod.fst).Nodup do
    throw (.invalidInitial "Duplicate handle ID in initial system. Supply distinct handle IDs.")
  for (id, h) in s.handles do
    unless (h.statements.map Prod.fst).Nodup do
      throw (.invalidInitial s!"Duplicate prepared statement ID. Supply distinct prepared statement IDs on handle {id}.")
    let keys := fun {α : Type} (schemas : Schemas α) =>
      schemas.attached.map fun a => (a.slot, a.name.folded)
    unless keys h.bindings == keys h.session.state.database do
      throw (.invalidInitial s!"Attached slots or names differ. Align the schema bindings and databases on handle {id}.")
    for slot in h.bindings.main :: h.bindings.temp :: h.bindings.attached.map (·.value) do
      if let some path := slot.file then
        unless (s.committed path).isSome do
          throw (.invalidInitial s!"Missing committed file {path}. Supply its image for handle {id}.")

/-- Start from a nonempty collection of alternative initial systems.
Validate identifiers within each alternative. For example, two
alternatives may use the same handle ID with different counters.
The supplied set defines the initial possibilities. No preceding
execution or database validity claim is certified. -/
def startAlternatives (systems : List SqliteSystem) : Except ExplorationError State := do
  if systems.isEmpty then
    throw (.invalidInitial "Empty list of initial systems. Supply at least one initial system.")
  for s in systems do validate s
  return ⟨RowFrontier.start systems, .empty, none⟩

/-- Start from one existing system, preserving open transactions,
bindings and prepared statements. An empty system has no open handles. -/
def startSystem (s : SqliteSystem) : Except ExplorationError State :=
  startAlternatives [s]

/-- For every database, {name}`start` represents exactly its single
{name}`initialSystem`. Proof sketch: specialize the list initialization
theorem to a singleton. -/
theorem denote_start (db : Database) :
    (start db).denote = fun s => s = initialSystem db := by
  simp [start, State.denote, RowFrontier.denote_start]
  rfl

/-- For every successful {name}`startAlternatives`, {name}`State.denote`
holds exactly for supplied systems. Initialization failure gives no state.
Proof sketch: only the successful validation branch constructs a state.
Apply the list initialization theorem in that branch. -/
theorem denote_startAlternatives {systems : List SqliteSystem} {state : State}
    (ok : startAlternatives systems = .ok state) :
    state.denote = fun s => s ∈ systems := by
  unfold startAlternatives at ok
  simp only [bind, Except.bind] at ok
  split at ok
  · contradiction
  · split at ok
    · contradiction
    · cases ok
      exact RowFrontier.denote_start systems

end Belay.Sqlite.Exploration
