import Belay.Sqlite.Model

set_option doc.verso true

/-! Check {name}`Belay.Sqlite.Model.SqliteSystem.inspect` distinguishes
absent handles, unknown counters, deferred transactions and per-pager
locks, including an attached writer. -/

namespace Belay.Sqlite.Model.ConnectionObservationExamples

/-- Leave the first handle outside a transaction and give the second a
deferred transaction. Retain unknown counters on the second connection. -/
private def handles : SqliteSystem :=
  let db : Schemas Database := .pair {} {}
  let h : SqliteHandle := {
    session := { state := { database := db, counters := .newConnection } }
    bindings := .pair {} {} }
  let deferred := { h with session := { state := { database := db, snapshot := some db,
                                                   counters := {} } } }
  { handles := [(1, h), (2, deferred)] }

#guard handles.inspect 0 == none
#guard handles.inspect 1 == some ⟨.newConnection, true, .inactive, .inactive, .inactive⟩
#guard handles.inspect 2 == some ⟨{}, false, .inactive, .inactive, .inactive⟩

/-- Include an attached pager in the maximum across the connection. -/
private def inspectAttached (access : FileAccess) : Option ConnectionObservation := do
  let db ← (Schemas.pair ({} : Database) {}).extend ⟨9, name! "aux", {}⟩
  let base : Schemas OpenSchema := .pair {} { access := .reader }
  let bindings ← base.extend ⟨9, name! "aux", { access }⟩
  let h : SqliteHandle := {
    session := { state := { database := db, snapshot := some db, counters := {} } }
    bindings }
  return h.observation

#guard inspectAttached .unlocked == some ⟨{}, false, .inactive, .read, .read⟩
#guard inspectAttached .pending == some ⟨{}, false, .inactive, .read, .write⟩
#guard FileAccess.reserved.transaction == .write
#guard FileAccess.exclusive.transaction == .write

/-- Inspect two alternatives with the same handle number. The second
has unknown counters and a known transaction state. -/
private def alternatives := RowFrontier.start [handles, { handles with
  handles := handles.handles.map fun (id, h) => (3 - id, h) }]

/-- Check {name}`RowFrontier.inspect` can establish a known field even
when a different field has no value. -/
private def auto := alternatives.inspect 1 (·.map (·.autocommit)) true none

/-- Request just the counter, which the second alternative lacks. -/
private def changes (n : Nat) := alternatives.inspect 1
  (fun h => h.bind fun c => c.counters.changes) n none

#guard auto.evidence.uniqueness auto.coverage == .multiple
#guard auto.next.complete && auto.next.slots.length == 1
#guard (changes 0).evidence.conformance (changes 0).coverage == .permitted
#guard (changes 0).evidence.uniqueness (changes 0).coverage == .undecided
#guard (changes 1).evidence.conformance (changes 1).coverage == .undecided
#guard !(changes 1).next.complete && (changes 1).next.slots.isEmpty
#guard (let after := auto.next.inspect 1 (fun h => h.bind fun c => c.counters.changes) 0 none
        after.evidence.uniqueness after.coverage == .unique)

end Belay.Sqlite.Model.ConnectionObservationExamples
