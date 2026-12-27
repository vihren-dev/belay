module

public import Belay.Sqlite.Model.Execution.Dispatch.SchemaStep
public import Belay.Sqlite.Model.Query.Exec
public import Belay.Sqlite.Model.Values.Exec

public section

set_option doc.verso true

/-! A selected scan order and step readings determine one delivery.
Retain its status and only publish a complete execution as a whole reply. -/

namespace Belay.Sqlite.Model
open Belay.Core.Effects

namespace SchemaPlan

/-- Apply the metadata of a read-only plan to a connection. For example,
a successful read can install the resolved trigger bindings. Isolate
these updates so they commute with row installation. -/
def readSuccessor (p : SchemaPlan) (c : SchemaConnection) : SchemaConnection :=
  { c with
    state := { c.state with
        schemaChanged := c.state.snapshot.isSome && c.state.schemaChanged
        triggers := some p.bindings }
    foreignKeys := p.after.foreignKeys
    recursiveTriggers := p.after.recursiveTriggers }

/-- Keep the output with its connection. A model limitation remains an
error, exactly as it does in {name}`finish`. This projection separates
observable results from the internal transition used to compute them. -/
def readObservation (p : SchemaPlan) (c : SchemaConnection) (o : Output) :
    Except String (Output × SchemaConnection) :=
  match o with
  | .unmodeled reason => .error reason
  | .rows .. | .done .. | .error .. | .oneOf .. | .permitted .. => .ok (o, p.readSuccessor c)

end SchemaPlan

/-- Input is already validated Julian milliseconds. Key by the full question,
including operation root. An absent key never borrows a neighbouring step. -/
def StepClock.fromReadings (lookup : RequestId → Option Int) : StepClock.Source := fun q => do
  let ms ← lookup q.id
  if valid : q.kind.permits ms then some ⟨ms, valid⟩ else none

/-- Read the supplied clock at the statement index for every step.
A missing clock leaves every request unanswered. Use this adapter only
for established fixed per-statement evidence. -/
def StepClock.fromStatement (clock : Option Clock) (index : Nat) : StepClock.Source :=
  fromReadings fun _ => clock.map (· index)

/-- A single chosen scan order yields one concrete sequence. Singleton ranks
prevent reordering answers after a step-specific reading has been assigned.
A prefix or missing input still has rows, but no whole-statement answer.
A failure after delivered rows cannot be expressed as a bare error. -/
def Resolved.StepProjection.Output.whole? (o : Resolved.StepProjection.Output) :
    Option Belay.Sqlite.Model.Output :=
  match o.status with
  | .finished _ => some (.rows (o.rows.map fun row => Bags.Bag.ofList [row]))
  | .failed (.fault .must) =>
    if o.rows.isEmpty then some (.error ExecutionError.functionError.primaryCode) else none
  | .stopped _ | .failed (.missing _) | .failed (.fault .none) | .failed (.fault .may) => none

/-- The scan producer exposes the source occurrences before selecting
their order. Equal payloads occupy separate positions and can reach
the projection at different native steps. -/
structure ScanInput where
  /-- Occurrences before filtering and projection, including duplicates. -/
  rows : List ResultRow
  /-- The resolved expressions and their caching policy. -/
  projection : Resolved.StepProjection

/-- Prepare an unsorted streaming scan with a total, clock-free filter.
Return none for a plan that needs another execution schedule. -/
def SchemaPlan.scanInput? (p : SchemaPlan) (c : SchemaConnection) (params : List Value)
    : Option ScanInput := do
  guard (!p.checkAll && p.privateEdit.isNone)
  let target ← c.focus p.slot
  let .query q [] := p.statement | none
  guard ((target.state.counters.firstUnknown p.statement.counterReads).isNone)
  let frame ← (scanFrame p.inputs c.state.database target.state.database).toOption
  -- No eager statementClock check. Filters are clock free and projection
  -- resolves every demanded site before ordinary expression evaluation.
  let ctx := Resolved.statementContext 0 target.state.counters params frame []
  let some projection := q.stepProjection ctx | none
  let input ← q.source ctx frame
  guard (input.fault == .none)
  return ⟨input.rows, projection⟩

/-- Reject missing or duplicated occurrences before evaluating any row.
Equal payloads still have distinct indices. -/
def ScanInput.arrange (input : ScanInput) (order : List Nat) : Option (List ResultRow) := do
  guard ((SqliteRequest.permutation input.rows.length).accepts order)
  let items := input.rows.toArray
  order.mapM fun i => items[i]?

/-- One producer-selected order of an eligible read-only plan. The caller
is responsible for picking an allowed order and reporting coverage.
This guard rejects lost or duplicated occurrences. -/
def SchemaPlan.streamScan? (p : SchemaPlan) (c : SchemaConnection) (params : List Value)
    (root : RequestScope) (source : StepClock.Source)
    (choose : List ResultRow → List Nat) (stop : Option Nat := none) :
    Option Resolved.StepProjection.Output := do
  let input ← p.scanInput? c params
  let rows ← input.arrange (choose input.rows)
  return input.projection.deliver source .stream (.start root) rows stop

/-- Consume an eligible scan to completion on its originating plan.
For example, two step readings and the selected order determine two
specific rows. Missing inputs and failures after a prefix have no whole
reply here. Use {name}`SchemaPlan.streamScan?` to retain that evidence. -/
def SchemaPlan.completedScan? (p : SchemaPlan) (c : SchemaConnection) (params : List Value)
    (root : RequestScope) (source : StepClock.Source)
    (choose : List ResultRow → List Nat) : Option (Output × SchemaConnection) := do
  let delivery ← p.streamScan? c params root source choose
  let output ← delivery.whole?
  (p.readObservation c output).toOption

end Belay.Sqlite.Model
