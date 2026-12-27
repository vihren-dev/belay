import Belay.Sqlite.Model

set_option doc.verso true

/-! Check {name}`Belay.Sqlite.Model.SchemaPlan.streamScan?` and
{name}`Belay.Sqlite.Model.Resolved.StepProjection.Output.whole?` against
step demand and completion status. A bound value of now is cached for the scan. Reading now from the
current row can demand a separate clock answer on every step. -/

namespace StreamScanExamples
open Belay.Sqlite.Model Belay.Core.Effects

open Resolved
/-- Allocate a fresh operation. -/
private def start : StepClock Value := StepClock.start RequestRoots.empty.automatic.1
/-- Use a constant and a changing date input. -/
private def scan : Query where
  sources := [⟨.inner, .table 0, none⟩]
  filter := none
  aggregate := false
  groupBy := []
  columns := [.scalar (.date .unixepoch (.cons (.parameter 1) .nil)),
    .scalar (.date .unixepoch (.cons (.column 0) .nil))]
  names := ["a", "b"]
  orderBy := []
  offset := 0
  limit := none
/-- Supply now as text. -/
private def now : List Value := [.text [110,111,119]]
/-- Deliver two matching rows with an optional host stop. -/
private def run (source : StepClock.Source) (stop : Option Nat := none) : Option StepProjection.Output := do
  let some p := scan.stepProjection { EvalContext.plain 0 with parameters := now } source | none
  some (p.deliver .stream start [now, now] stop)
/-- Answer the first step only. -/
private def partialRead := StepClock.fromReadings fun id =>
  if id == start.question.id then some 210866760000000 else none
/-- Advance two seconds before the second step. -/
private def both := StepClock.fromReadings fun id =>
  [(start.question.id, 210866760000000), (start.advance.question.id, 210866760002000)].lookup id

#guard match (run both).bind (·.whole?) with
  | some (.rows result) =>
    result.length == 2 && sampleRows result ==
      [[.integer 0, .integer 0], [.integer 0, .integer 2]]
  | _ => false
#guard match run partialRead with
  | some o => o.whole?.isNone && o.rows.length == 1 &&
    (match o.status with
    | .failed (.missing id) => id == start.advance.question.id
    | _ => false)
  | _ => false
#guard match run partialRead (some 1) with
  | some o => o.whole?.isNone && o.rows.length == 1 && (o.status matches .stopped _)
  | _ => false
#guard match (run (StepClock.fromStatement (some fun i => 210866760000000 + i * 1000) 3)).bind (·.whole?) with
  | some (.rows result) => sampleRows result == List.replicate 2 [.integer 3, .integer 3]
  | _ => false

/-- Store two occurrences with identical SQL values. -/
private def db : Database :=
  let t : CatalogTable := { columns := [{ name := .ofString "x", declaredType := none }] }
  { ({} : Database).createTable (.ofString "t") t with rows := [[⟨1, now⟩, ⟨2, now⟩]] }
/-- Use a single main database. -/
private def c : SchemaConnection := { state := { database := .pair db {} } }
/-- Resolve against the source catalog. -/
private def plan : SchemaPlan := {
  slot := .main, inputs := [], statement := .query scan [], after := { catalog := db.catalog },
  checkAll := false, bindings := {} }
/-- Read the actual table using a supplied order. -/
private def fromPlan := plan.streamScan? c now RequestRoots.empty.automatic.1 both
#guard match plan.completedScan? c now RequestRoots.empty.automatic.1 both (fun _ => [0,1]) with
  | some (.rows result, next) => next.state.database.main == db &&
    sampleRows result == [[.integer 0, .integer 0], [.integer 0, .integer 2]]
  | _ => false
#guard (fromPlan (fun _ => [0,0])).isNone

#guard (fromPlan (fun _ => [0])).isNone
#guard (plan.completedScan? c now RequestRoots.empty.automatic.1 partialRead (fun _ => [0,1])).isNone

/-- Swap source rows that differ in their use of the clock. The dynamic
reading follows the position of now in the selected order. -/
private def mixed (order : List Nat) : Option (List (List Value)) := do
  let other := { db with rows := [[⟨1, now⟩, ⟨2, [.null]⟩]] }
  let conn := { c with state.database := .pair other {} }
  let (.rows rows, _) ← plan.completedScan? conn now RequestRoots.empty.automatic.1 both
    (fun _ => order) | none
  return sampleRows rows

#guard mixed [0,1] == some [[.integer 0, .integer 0], [.integer 0, .null]]
#guard mixed [1,0] == some [[.integer 0, .null], [.integer 0, .integer 2]]

/-- A certain fault can replace the whole answer only before the first row. -/
private def failure (rows : List (List Value)) : StepProjection.Output :=
  ⟨rows, .failed (.fault .must)⟩

#guard match (failure []).whole? with
  | some (.error code) => code == ExecutionError.functionError.primaryCode
  | _ => false
#guard (failure [[.null]]).whole?.isNone

end StreamScanExamples
