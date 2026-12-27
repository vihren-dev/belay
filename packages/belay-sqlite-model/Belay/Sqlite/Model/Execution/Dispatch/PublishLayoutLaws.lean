module

import Belay.Sqlite.Model.Catalog
public import Belay.Sqlite.Model.Execution.Dispatch.InstallLaws
import all Belay.Sqlite.Model.Execution.Dispatch.InstallLaws
import all Belay.Sqlite.Model.Execution.Dispatch.RowComponents
import all Belay.Sqlite.Model.Execution.Dispatch.SessionJournal
import all Belay.Sqlite.Model.Execution.State.System

public section

set_option doc.verso true

/-! Transport installations through file publication and notification of peers. -/

namespace Belay.Sqlite.Model.LayoutAssignment
open SqliteSystem

/-- For every system, file path, database and lookup, installing after
{name}`SqliteSystem.store` equals storing the transformed file after
installation. Other files stay in order. Proof sketch: filtering uses
only the file path, which installation preserves. -/
theorem install_store (f : Lookup) (s : SqliteSystem) (file : String) (db : Database) :
    install f (s.store file db) = (install f s).store file (database f (.file file) db) := by
  simp only [store, install, List.map_cons, List.filter_map]
  rfl

/-- For every lookup, handle, ID, plan, requests and executions with
the same transition success and corresponding next sessions,
{name}`SqliteHandle.completed` commutes with {name}`onHandle`.
Different success or unrelated sessions impose no requirement.
Proof sketch: trigger invalidation, locks, expiry and schema versions
depend on the catalogs and transaction flags, all preserved by the lookup. -/
theorem onHandle_completed (f : Lookup) (id : Int) (h : SqliteHandle)
    (plan : SchemaPlan) (wanted : Requests) (x y : SchemaExecution)
    (success : (x.transition matches .next _) = (y.transition matches .next _))
    (next : y.next = onConnection f id x.next) :
    onHandle f id (h.completed plan wanted x) =
      (onHandle f id h).completed plan wanted y := by
  have temp (db : Schemas Database) :
      (schemas f (.live id) db).temp.catalog = db.temp.catalog := by simp [schemas, database]
  cases hx : x.transition <;> cases hy : y.transition <;>
    simp [hx, hy] at success
  all_goals
    simp only [SqliteHandle.completed, next, onHandle, onConnection, temp,
      hx, hy, Option.isNone_map, Option.isSome_map]
    split <;> split <;> rfl

/-- For every lookup {lit}`f`, ID, file, original image {lit}`db`,
replacement {lit}`changed` and unlocked handle on the file, assume
applying the live MAIN lookup for this ID to {lit}`db` gives {lit}`changed`.
If a snapshot exists, require the same for saved MAIN. Refreshing
with {lit}`db` then applying {name}`onHandle` equals refreshing the
transformed handle with {lit}`changed`. No claim
follows without these premises. Proof sketch: refresh replaces MAIN and
the saved MAIN, leaving all private slots in their respective families. -/
theorem onHandle_refresh (f : Lookup) (id : Int) (file : String) (db changed : Database)
    (h : SqliteHandle) (same : h.file = some file) (idle : h.access = .unlocked)
    (live : database f (.live id .main) db = changed)
    (saved : h.session.state.snapshot.isSome → database f (.saved id .main) db = changed) :
    onHandle f id (refresh file db h) = refresh file changed (onHandle f id h) := by
  have fileEq : (onHandle f id h).file = some file := same
  have lock : (onHandle f id h).access = .unlocked := idle
  simp only [refresh, same, idle, fileEq, lock, beq_self_eq_true, Bool.true_and, ↓reduceIte]
  cases snapshot : h.session.state.snapshot with
  | none =>
    simp [SqliteHandle.withMain, SqliteHandle.current, onHandle, onConnection,
      snapshot, schemas, Schemas.mapWithId_setMain, live]
  | some old =>
    have oldEq := saved (by simp [snapshot])
    simp [SqliteHandle.withMain, SqliteHandle.current, onHandle, onConnection,
      snapshot, schemas, Schemas.mapWithId_setMain, live, oldEq]

/-- For every lookup, peer ID, file, old and new incoming databases
and peer, require agreement on live and any saved MAIN only when the
peer is unlocked on this file. For any schema-change flag,
{name}`SqliteSystem.notifyPeer` then commutes with {name}`onHandle`.
No result follows if required images differ. Proof sketch: a locked or
unrelated peer is unchanged. For others, refresh commutes and invalidation
touches only bindings and triggers. -/
theorem onHandle_notify (f : Lookup) (id : Int) (file : String) (db changed : Database)
    (ddl : Bool) (h : SqliteHandle)
    (agree : h.file = some file → h.access = .unlocked →
      database f (.live id .main) db = changed ∧
      (h.session.state.snapshot.isSome → database f (.saved id .main) db = changed)) :
    onHandle f id (notifyPeer file db ddl h) =
      notifyPeer file changed ddl (onHandle f id h) := by
  have fileEq : (onHandle f id h).file = h.file := rfl
  have lock : (onHandle f id h).access = h.access := rfl
  simp only [notifyPeer, fileEq, lock]
  split
  · rfl
  · rename_i active
    simp at active
    obtain ⟨live, saved⟩ := agree active.1 active.2
    rw [← onHandle_refresh f id file db changed h active.1 active.2 live saved]
    split <;> rfl

/-- For any lookup, system, acting ID, file and database, this predicate
requires every handle listed in the system under a different ID that is
unlocked on this same file to meet both conditions. Applying the lookup
to the database as live MAIN must equal applying it as the file. If the
peer has a snapshot, applying it as saved MAIN must also give that file
image. Other handles and absent snapshots impose no further condition. -/
def Mirrors (f : Lookup) (s : SqliteSystem) (id : Int) (file : String) (db : Database) : Prop :=
  ∀ i peer, (i, peer) ∈ s.handles → i ≠ id → peer.file = some file → peer.access = .unlocked →
    database f (.live i .main) db = database f (.file file) db ∧
    (peer.session.state.snapshot.isSome →
      database f (.saved i .main) db = database f (.file file) db)

/-- Updating the file and its peers commutes with installation whenever
all refreshed peer images agree with the file.
Proof sketch: preserve the filter on actor IDs and apply notification
agreement at each remaining peer. -/
private theorem broadcast (f : Lookup) (s : SqliteSystem) (id : Int) (file : String)
    (ddl : Bool) (next : SqliteHandle) (db : Database)
    (agree : Mirrors f s id file db) :
    install f { s.store file db with handles := (id, next) ::
      (s.handles.filter (·.1 != id)).map fun (i, peer) => (i, notifyPeer file db ddl peer) } =
    { (install f s).store file (database f (.file file) db) with handles := ((id, onHandle f id next) ::
      ((install f s).handles.filter (·.1 != id)).map (fun (i, peer) =>
        (i, notifyPeer file (database f (.file file) db) ddl peer))) } := by
  simp only [store, install, List.map_cons, List.filter_map, List.map_map, Function.comp_def,
    SqliteSystem.mk.injEq, true_and, List.cons.injEq]
  refine ⟨rfl, ?_⟩
  apply List.map_congr_left
  rintro ⟨i, peer⟩ mem
  have pair := List.mem_filter.mp mem
  exact congrArg (Prod.mk i) (onHandle_notify f i file db _ ddl peer
    (agree i peer pair.1 (by simpa using pair.2)))

/-- For every system, ID, handle, plan, requests, lookup and pair of
executions with matching success and transformed next session, suppose
that for any MAIN backing file the completed MAIN and the unlocked
peers specified by {name}`Mirrors` agree with the transformed file.
Then {name}`SqliteSystem.publishSession` followed by {name}`install`
equals publishing the second execution on the installed system and
handle. No guarantee follows for inconsistent images or executions.

Proof sketch: handle completion preserves bindings. Snapshot presence
and access checks choose the same publication branch. Local publication
uses {name}`install_putHandle`. File publication applies the per-peer
notification law through the list of other handles. -/
theorem install_publishSession (f : Lookup) (s : SqliteSystem) (id : Int)
    (h : SqliteHandle) (plan : SchemaPlan) (wanted : Requests) (x y : SchemaExecution)
    (success : (x.transition matches .next _) = (y.transition matches .next _))
    (next : y.next = onConnection f id x.next)
    (agree : ∀ file, h.file = some file →
      let db := (h.completed plan wanted x).session.state.database.main
      database f (.live id .main) db = database f (.file file) db ∧ Mirrors f s id file db) :
    install f (s.publishSession id h plan wanted x) =
      (install f s).publishSession id (onHandle f id h) plan wanted y := by
  have fileEq : (onHandle f id h).file = h.file := rfl
  have lock : (onHandle f id h).access = h.access := rfl
  have snap : (onHandle f id h).session.state.snapshot.isSome = h.session.state.snapshot.isSome :=
    Option.isSome_map ..
  have after : y.next.state.snapshot = x.next.state.snapshot.map (schemas f (.saved id)) := by
    rw [next]; rfl
  simp only [publishSession, fileEq, lock, snap, after,
    ← onHandle_completed f id h plan wanted x y success next]
  cases file : h.file <;> cases saved : x.next.state.snapshot <;>
    simp only [Option.map_none, Option.map_some] <;> try exact install_putHandle ..
  split
  · exact install_putHandle ..
  · rename_i path _
    obtain ⟨main, peers⟩ := agree path file
    have current (n : SqliteHandle) : (onHandle f id n).session.state.database.main =
        database f (.live id .main) n.session.state.database.main := by
      simp [onHandle, onConnection, schemas]
    rw [current, main]
    exact broadcast f s id path _ _ _ peers

end Belay.Sqlite.Model.LayoutAssignment
