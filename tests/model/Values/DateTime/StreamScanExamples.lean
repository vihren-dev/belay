import Belay.Core.Effects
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
  let some p := scan.stepProjection { EvalContext.plain 0 with parameters := now } | none
  some (p.deliver source .stream start [now, now] stop)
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

/-- Keep a prepared read across cursor reset. A peer can prevent the
first read by holding a pending lock on the same file. -/
private def session (busy : Bool) : SqliteSystem :=
  let prepared : PreparedSql := {
    sql := .commit, api := .v2, plan,
    wanted := .pair .reader .unlocked, dependencies := [(.main, 0)] }
  let h : SqliteHandle := {
    session := c, bindings := .pair { file := some "main" } {},
    statements := [(17, prepared)] }
  let peer := { h with bindings := .pair { file := some "main", access := .pending } {}, statements := [] }
  { files := [("main", db)], handles := (1, h) :: (if busy then [(2, peer)] else []) }

/-- Check {name}`SqliteSystem.scanCall?` on a saved plan. Direct SQL is
irrelevant for a prepared call. Cover lock contention, a missing clock
reading, an early stop and complete delivery. -/
private def call (s : SqliteSystem) (source : StepClock.Source) (stop : Option Nat) :=
  s.scanCall? 1 (some 17) ⟨Profile.pinned, .execution⟩ .commit now 0
    RequestRoots.empty.automatic.1 source (fun _ => [0,1]) stop

#guard (call (session true) both none).isNone
#guard match call (session false) partialRead none with
  | some x => x.delivery.rows.length == 1 && x.closed.isNone
  | none => false
#guard match call (session false) partialRead (some 1) with
  | some ⟨o, some s⟩ => o.whole?.isNone && o.rows.length == 1 &&
    (s.handles.lookup 1).any (fun h => h.session.state.database.main == db &&
      (h.statements.lookup 17).isSome && h.access == .unlocked)
  | _ => false
#guard match call (session false) both none with
  | some ⟨o, some _⟩ => o.whole?.isSome && o.rows == [[.integer 0, .integer 0], [.integer 0, .integer 2]]
  | _ => false

/-- No nested execution is needed in this single-table example. -/
private inductive NoScope : Type → Type → Type 1

/-- Choose the default legal order for each engine question. -/
private def policy : Policy SqliteRequest.semantics := fun q engine =>
  let known := q.kind.sample_isSome_iff.mpr engine
  ⟨q.kind.sample.get known, q.kind.sample_sound (Option.some_get known).symm⟩

/-- Run one request program without reading beyond this host operation. -/
private def interpret {α : Type} (read : StepClock.Source)
    (prog : Program (Operations SqliteRequest Unit Unit RequestId) NoScope α) :=
  prog.fold ((ScanCursor.clockInputs read).concrete policy (fun {_ _} op => nomatch op)) ()

/-- Check {name}`ScanInput.openCursor` and {name}`ScanCursor.step` through
the ordinary handler. Opening does not read time. Step one returns a
row even when the environment cannot supply step two. Resuming the same
cursor with the second input leaves the cached first column unchanged.
With {name}`ScanCursor.clockInputs`, {name}`ScanCursor.foldSteps` stops
at limits zero and one and reports the same missing second reading and
first row when there is no limit. -/
private def resume : Bool := Id.run do
  let some input := plan.scanInput? c now | return false
  let .ret (.ok (some cursor)) _ := interpret (fun _ => none)
    (input.openCursor RequestRoots.empty.automatic.1) | return false
  let collect := ScanCursor.foldSteps (Scope := NoScope) (ScanCursor.clockInputs partialRead)
    policy (fun {_ _} op => nomatch op) cursor
  let some ⟨[], .stopped _⟩ := collect (some 0) | return false
  let some ⟨[first], .stopped _⟩ := collect (some 1) | return false
  let some ⟨[seen], .failed (.missing gap)⟩ := collect none | return false
  let .ret (.ok (.row a next)) _ := interpret partialRead cursor.step | return false
  let .unsupported missing := interpret partialRead next.step | return false
  let .ret (.ok (.row b last)) _ := interpret both next.step | return false
  let .ret (.ok .done) _ := interpret (fun _ => none) last.step | return false
  return a == first && a == seen && missing == gap &&
    a == [.integer 0, .integer 0] && b == [.integer 0, .integer 2] &&
    missing == start.advance.question.id

#guard resume

end StreamScanExamples
