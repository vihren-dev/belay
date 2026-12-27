module

public import Belay.Sqlite.Model.Execution.Dispatch.RowComponents
public import Belay.Sqlite.Model.Execution.Dispatch.SessionJournal
public import Belay.Sqlite.Model.Execution.Dispatch.SessionStep
import all Belay.Sqlite.Model.Execution.Dispatch.SessionStep
import all Belay.Sqlite.Model.Execution.Dispatch.RowComponents
import all Belay.Sqlite.Model.Execution.Dispatch.SessionJournal
import all Belay.Sqlite.Model.Execution.Dispatch.SchemaTriggers
import all Belay.Sqlite.Model.Execution.State.System

public section

set_option doc.verso true

/-! Transport a simultaneous assignment across publication of a read. -/

namespace Belay.Sqlite.Model.LayoutAssignment

/-- Apply a row lookup to every slot of one connection using the handle
ID. Keep live and saved images separate so a rollback can still restore
its own rows. For example, a lookup may change live MAIN alone. With
no snapshot, supply only live replacements and the snapshot stays absent. -/
def onConnection (f : Lookup) (id : Int) (c : SchemaConnection) : SchemaConnection :=
  { c with state := { c.state with
    database := schemas f (.live id) c.state.database
    snapshot := c.state.snapshot.map (schemas f (.saved id)) } }

/-- Apply {name}`onConnection` to a handle while retaining its bindings
and cached statements. For example, changing TEMP rows preserves the
MAIN lock. Use {name}`onConnection` directly for a session alone. -/
def onHandle (f : Lookup) (id : Int) (h : SqliteHandle) : SqliteHandle :=
  { h with session := onConnection f id h.session }

/-- For every row lookup, system, ID and handle, applying {name}`install`
after {name}`SqliteSystem.putHandle` equals installing first and then
putting the handle transformed by {name}`onHandle` at that ID. This
also covers adding a previously absent ID.

Proof sketch: installation preserves IDs, so filtering removes exactly
the same entries on both sides. -/
theorem install_putHandle (f : Lookup) (s : SqliteSystem) (id : Int) (h : SqliteHandle) :
    install f (s.putHandle id h) = (install f s).putHandle id (onHandle f id h) := by
  simp only [SqliteSystem.putHandle, install, List.map_cons, List.filter_map]
  rfl

/-- For every row lookup, system and ID, {name}`List.lookup` on handles
after {name}`install` returns the first matching handle transformed by
{name}`onHandle`, or {name}`Option.none` if absent. For example, the
first of two entries with the same ID still wins.

Proof sketch: induct on the handle list and test the head ID. -/
theorem lookup_install (f : Lookup) (s : SqliteSystem) (id : Int) :
    (install f s).handles.lookup id = (s.handles.lookup id).map (onHandle f id) := by
  change (s.handles.map (fun p => (p.1, onHandle f p.1 p.2))).lookup id = _
  induction s.handles with
  | nil => rfl
  | cons p tail ih =>
    rcases p with ⟨key, h⟩
    by_cases e : id = key
    · simp [List.lookup, e]
    · simp [List.lookup, beq_eq_false_iff_ne.mpr e, ih]

/-- For any row lookup, ID, handle, plan, requests and two executions,
suppose the plan contains any {name}`Resolved.Statement.query` and the
second successor is {name}`onConnection` applied to the first successor.
Then applying {name}`onHandle` after {name}`SqliteHandle.completed` for
the first execution equals completing the second on the transformed
handle with the same plan and requests. The outputs may differ, for
example in row order. Other statements or unrelated successors fall
outside the claim.

Proof sketch: a query performs no schema edits. Installation preserves
transaction presence and the flags that determine statement expiry. -/
theorem onHandle_completed_query (f : Lookup) (id : Int) (h : SqliteHandle)
    (plan : SchemaPlan) (wanted : Requests) (x y : SchemaExecution)
    {q nested} (query : plan.statement = .query q nested)
    (next : y.next = onConnection f id x.next) :
    onHandle f id (h.completed plan wanted x) =
      (onHandle f id h).completed plan wanted y := by
  simp only [SqliteHandle.completed, query, Resolved.Statement.changesSchema, Bool.false_and,
    next, onHandle, onConnection, Option.isNone_map, Option.isSome_map, Bool.false_or]
  split <;> rfl

/-- For every system, ID, handle, plan, requests and execution,
{name}`SqliteSystem.publishSession` equals {name}`SqliteSystem.putHandle`
at that ID with the result of {name}`SqliteHandle.completed` if any of
these conditions holds.

* The handle has no MAIN file.
* The successor has a snapshot.
* MAIN access is {name}`FileAccess.unlocked` and the MAIN request differs
  from {name}`FileAccess.reserved`.

For example, the first case covers private memory. When all three fail,
the theorem gives no guarantee about publication to peers.

Proof sketch: only an idle successor with a backing file reaches the
lock test. In that branch the third condition makes publication local. -/
theorem publishSession_local (s : SqliteSystem) (id : Int) (h : SqliteHandle)
    (plan : SchemaPlan) (wanted : Requests) (x : SchemaExecution)
    (reader : h.file = none ∨ x.next.state.snapshot.isSome ∨
      h.access = .unlocked ∧ wanted.main ≠ .reserved) :
    s.publishSession id h plan wanted x = s.putHandle id (h.completed plan wanted x) := by
  unfold SqliteSystem.publishSession
  split
  · rename_i file hf hs
    simp [hf, hs] at reader
    simp [reader.1, reader.2]
  · rfl

/-- For every row lookup, system, ID, handle, plan, requests and two
executions, assume all three conditions hold.

* The plan contains any {name}`Resolved.Statement.query`.
* The handle has no MAIN file, the first successor has a snapshot,
  or MAIN access is {name}`FileAccess.unlocked` and the MAIN request
  differs from {name}`FileAccess.reserved`.
* The second successor equals {name}`onConnection` applied to the first.

Then applying {name}`install` after {name}`SqliteSystem.publishSession`
for the first execution equals publishing the second on the installed
system with {name}`onHandle` applied to the handle and the same ID, plan
and requests. For example, two executions may return different row
orders. The claim concerns systems alone and gives no guarantee when
a premise fails.

Proof sketch: installation preserves the local branch of
{name}`publishSession_local`. Combine {name}`install_putHandle` with
{name}`onHandle_completed_query`. -/
theorem install_publishSession_query (f : Lookup) (s : SqliteSystem) (id : Int) (h : SqliteHandle)
    (plan : SchemaPlan) (wanted : Requests) (x y : SchemaExecution)
    {q nested} (query : plan.statement = .query q nested)
    (reader : h.file = none ∨ x.next.state.snapshot.isSome ∨
      h.access = .unlocked ∧ wanted.main ≠ .reserved)
    (next : y.next = onConnection f id x.next) :
    install f (s.publishSession id h plan wanted x) =
      (install f s).publishSession id (onHandle f id h) plan wanted y := by
  rw [publishSession_local _ _ _ _ _ _ reader, install_putHandle,
    onHandle_completed_query f id h plan wanted x y query next, publishSession_local]
  simpa only [next, onConnection, Option.isSome_map,
    onHandle, SqliteHandle.file, SqliteHandle.access] using reader

/-- For every row lookup, system, ID and handle, {name}`SqliteSystem.locks`
after {name}`install` with the handle transformed by {name}`onHandle`
returns the original peer lock list in order. For example, two peers
holding reader locks still contribute two entries.

Proof sketch: the lock filter reads only IDs and bindings, both
preserved by the handle map. -/
theorem locks_install (f : Lookup) (s : SqliteSystem) (id : Int) (h : SqliteHandle) :
    (install f s).locks id (onHandle f id h) = s.locks id h := by
  simp only [SqliteSystem.locks, install, List.filterMap_map]
  rfl

/-- For every row lookup, ID, handle and prepared statement, suppose
projecting {name}`Database.catalog` over the live databases after
{name}`schemas` yields the original catalog family. Then
{name}`PreparedSql.livePlan` gives the same plan on the handle transformed
by {name}`onHandle` as on the original. For example, a different row
order can reuse the same plan. The premise concerns live catalogs only
and gives no guarantee if they change.

Proof sketch: the catalog equality preserves the inputs and fallback
bindings. Installation also preserves connection flags and cached bindings. -/
theorem livePlan_onHandle (f : Lookup) (id : Int) (h : SqliteHandle) (p : PreparedSql)
    (catalogs : (schemas f (.live id) h.session.state.database).map Database.catalog =
      h.session.state.database.map Database.catalog) :
    p.livePlan (onHandle f id h) = p.livePlan h := by
  simp only [PreparedSql.livePlan, onHandle, onConnection, catalogs]

end Belay.Sqlite.Model.LayoutAssignment
