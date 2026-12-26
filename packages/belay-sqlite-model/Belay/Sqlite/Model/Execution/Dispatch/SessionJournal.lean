module

public import Belay.Sqlite.Model.Execution.Dispatch.SchemaAccess
import Belay.Sqlite.Model.Catalog.Exec -- shake: keep
import Belay.Sqlite.Model.Mutation.Exec -- shake: keep

public section

set_option doc.verso true

/-! Publishing a transaction on a handle with private schemas. -/

namespace Belay.Sqlite.Model

/-- Advance the schema generation even when a sequence of edits
restores the original definition. A rollback of DDL also invalidates
statements prepared against the tentative schema. -/
def OpenSchema.advance (b : OpenSchema) (wanted : FileAccess) (ddl idle rollback : Bool) : OpenSchema :=
  let changed := ddl || (rollback && b.edited)
  { b with access := if idle then .unlocked else SqliteSystem.acquire b.access wanted,
           version := if changed then b.version + 1 else b.version,
           edited := !idle && (b.edited || ddl) }

/-- Mark all saved statements for a new preparation following a
change to TEMP or a connection setting. -/
def SqliteHandle.expire (h : SqliteHandle) : SqliteHandle :=
  { h with statements := h.statements.map fun (id, p) => (id, { p with expired := true }) }

/-- Apply one complete local outcome. Journal access and schema
generations follow the same branch as the statement output. -/
def SqliteHandle.completed (h : SqliteHandle) (plan : SchemaPlan) (wanted : Requests)
    (x : SchemaExecution) : SqliteHandle :=
  let idle := x.next.state.snapshot.isNone
  let rollback := h.session.state.snapshot.isSome && idle && !plan.statement.commits
  let ddl := plan.statement.changesSchema && (x.transition matches .next _)
  let mainEdit := ddl && plan.slot == .main
  let tempEdit := ddl && (plan.slot == .temp ||
    (wanted.temp == .reserved && h.session.state.database.temp.catalog != x.next.state.database.temp.catalog))
  let main := h.bindings.main.advance wanted.main mainEdit idle rollback
  let temp := h.bindings.temp.advance wanted.temp tempEdit idle rollback
  let next := { h with session := x.next, bindings := (h.bindings.setMain main).setTemp temp }
  if tempEdit || (plan.statement matches .setting ..) || (rollback && h.session.state.schemaChanged)
  then next.expire else next

namespace SqliteSystem

/-- Replace only the named handle, including preparation effects when
the SQL program has not yet run. -/
def putHandle (s : SqliteSystem) (id : Int) (h : SqliteHandle) : SqliteSystem :=
  { s with handles := (id, h) :: s.handles.filter (·.1 != id) }

/-- An unlocked peer sees the new committed image even on rollback of
a private transaction. Schema changes invalidate cached MAIN resolution
and force TEMP triggers to bind afresh on the next schema load. -/
def notifyPeer (file : String) (db : Database) (ddl : Bool) (h : SqliteHandle) : SqliteHandle :=
  if h.file != some file || h.access != .unlocked then h
  else
    let fresh := refresh file db h
    if !ddl then fresh else
      let main := { h.bindings.main with version := h.bindings.main.version + 1, loaded := false }
      { fresh with
        bindings := h.bindings.setMain main
        session := { fresh.session with state := { fresh.session.state with triggers := none } } }

/-- Publish only completed MAIN writes. A TEMP-only transaction leaves
all other connections untouched. -/
def publishSession (s : SqliteSystem) (id : Int) (h : SqliteHandle) (plan : SchemaPlan)
    (wanted : Requests) (x : SchemaExecution) : SqliteSystem :=
  let next := h.completed plan wanted x
  match h.file, x.next.state.snapshot with
  | some file, none =>
    if (h.session.state.snapshot.isSome && !plan.statement.commits) ||
        (h.access == .unlocked && wanted.main != .reserved) then s.putHandle id next
    else
      let ddl := h.bindings.main.edited || next.bindings.main.version != h.bindings.main.version
      let db := next.session.state.database.main
      let peers := s.handles.filter (·.1 != id)
      let others := peers.map fun (i, peer) => (i, notifyPeer file db ddl peer)
      { s.store file db with handles := (id, next) :: others }
  | _, _ => s.putHandle id next

/-- An implicit busy commit discards both images. An earlier ABORT
error remains observable, while a retained FAIL still needs a commit.
Completed subprograms have already credited their changes even though
the outer write never adds its own count. -/
def blockedExecution (s : SqliteSystem) (id : Int) (h : SqliteHandle) (write : Bool)
    (x : SchemaExecution) : SystemExecution :=
  let output := if x.output.isError && !(haltError x.transition matches some .constraintFail)
    then x.output else Output.error 5
  let attempt := { h with session := x.next }
  let counts := x.run.counts
  let nested := counts.total - counts.changes.getD 0
  let old := h.session.state
  let counters := { old.counters with totalChanges := old.counters.totalChanges.map (· + nested) }
  let credited := { h with session := { h.session with state := { old with counters } } }
  ⟨output, s.busyState id credited write attempt.current⟩

end SqliteSystem
end Belay.Sqlite.Model
