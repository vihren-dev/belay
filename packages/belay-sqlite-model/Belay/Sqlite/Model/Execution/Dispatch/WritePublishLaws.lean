module

public import Belay.Sqlite.Model.Execution.Dispatch.WriteStepLaws
public import Belay.Sqlite.Model.Catalog
public import Belay.Sqlite.Model.Execution.Dispatch.FocusLaws
import all Belay.Sqlite.Model.Execution.Dispatch.FocusLaws
import all Belay.Sqlite.Model.Execution.Dispatch.RowComponents
import all Belay.Sqlite.Model.Execution.Dispatch.InstallLaws
import all Belay.Sqlite.Model.Execution.Dispatch.SchemaStep
import all Belay.Sqlite.Model.Execution.Dispatch.ConnectionStep
import all Belay.Sqlite.Model.Execution.Dispatch.ScriptExecution
import all Belay.Sqlite.Model.Execution.State.SqlState

public section

set_option doc.verso true

/-! Publish a write across the schema family, including rollback of other slots. -/

namespace Belay.Sqlite.Model.LayoutAssignment

variable (f : Lookup) (id : Int)

/-- Transport row images through publication of a non-control write.
Supply the incoming snapshot flag. When an error ends the transaction
all visible slots now use their saved patches, including untouched TEMP
and attached databases. In an idle session use the live patches. -/
@[expose] def onPublished (had : Bool) (c : SchemaConnection) : SchemaConnection :=
  { c with state := { c.state with
    database := schemas f (if had && c.state.snapshot.isNone then .saved id else .live id) c.state.database
    snapshot := c.state.snapshot.map (schemas f (.saved id)) } }

/-- For every plan other than COMMIT and every focused result that does
not begin a transaction, publication after a live patch agrees with
{name}`onPublished` after publication. Proof sketch: commute replacement
with the slot-aware map, preserving a missing destination. Inspect the
snapshot flags to identify the restored or current database family. -/
private theorem publish_live (p : SchemaPlan) (c : SchemaConnection) (t : Connection)
    (noBegin : c.state.snapshot.isSome = false → t.state.snapshot.isSome = false)
    (ordinary : p.statement.commits = false) :
    (onConnection f id c).publish p (onFocus f id p.slot t) =
      (c.publish p t).map (onPublished f id c.state.snapshot.isSome) := by
  simp only [SchemaConnection.publish, onConnection, onFocus, schemas, Schemas.replace_mapWithId]
  cases h : c.state.database.replace p.slot t.state.database with
  | none => rfl
  | some updated =>
    rcases Option.eq_none_or_eq_some c.state.snapshot with snap | ⟨_, snap⟩ <;>
      rcases Option.eq_none_or_eq_some t.state.snapshot with after | ⟨_, after⟩ <;>
      first | have bad := noBegin (by rw [snap]; rfl); rw [after] at bad; contradiction
            | simp only [snap, after, ordinary]; rfl

/-- For every transaction-ending publication other than COMMIT, any
transformation of the local result database gives the same publication
as the live transformation. Proof sketch: replacement succeeds exactly
when the destination exists. If present, the saved family replaces
the provisional result regardless of its contents. -/
private theorem publish_restore (p : SchemaPlan) (c : SchemaConnection) (t : Connection)
    (openTxn : c.state.snapshot.isSome = true) (ended : t.state.snapshot = none)
    (ordinary : p.statement.commits = false) (g : Database → Database) :
    c.publish p (t.mapImages g (database f (.saved id p.slot))) =
      c.publish p (t.mapImages (database f (.live id p.slot)) (database f (.saved id p.slot))) := by
  obtain ⟨saved, eq⟩ := Option.isSome_iff_exists.mp openTxn
  simp only [SchemaConnection.publish, Connection.mapImages, SqlState.mapImages, ended, ordinary, eq]
  have same : (c.state.database.replace p.slot (g t.state.database)).isSome =
      (c.state.database.replace p.slot (database f (.live id p.slot) t.state.database)).isSome :=
    by simp
  cases h : c.state.database.replace p.slot (g t.state.database) <;>
    cases k : c.state.database.replace p.slot (database f (.live id p.slot) t.state.database) <;>
    rw [h, k] at same <;> first | rfl | contradiction

/-- For every non-committing plan and transition that does not start
a transaction, publishing the transformed local result maps the whole
successor using {name}`onPublished`. An absent destination remains
absent. Proof sketch: use the live transformation unless a terminal
failure restores the snapshot, where {name}`publish_restore` applies. -/
theorem publish_afterStep (p : SchemaPlan) (c : SchemaConnection) (t : Connection)
    (ordinary : p.statement.commits = false) (counts : Counts) (tr : SqlTransition)
    (noBegin : c.state.snapshot.isSome = false →
      (t.afterStep p.after counts tr).state.snapshot.isSome = false) :
    let mapped := tr.mapImages (database f (.live id p.slot)) (database f (.saved id p.slot))
      c.state.snapshot.isSome
    (onConnection f id c).publish p ((onFocus f id p.slot t).afterStep p.after counts mapped) =
      (c.publish p (t.afterStep p.after counts tr)).map (onPublished f id c.state.snapshot.isSome) := by
  dsimp only
  rw [← publish_live f id p c _ noBegin ordinary]
  cases tr with
  | next => rfl
  | halt o =>
    cases o with
    | success | pending => rfl
    | failure i e db =>
      by_cases opened : c.state.snapshot.isSome = true
      · simp only [SqlTransition.mapImages, opened, ↓reduceIte]
        exact publish_restore f id p (onConnection f id c)
          (t.afterStep p.after counts (.halt (.failure i e db)))
          (by simp [onConnection, opened]) rfl ordinary (database f (.saved id p.slot))
      · simp only [SqlTransition.mapImages, opened]
        rfl

/-- For any idle target and any non-control statement, advancing any
run leaves the target idle. Proof sketch: publication preserves the
absent snapshot on success and each failure path. -/
theorem advanceRun_idle (p : SchemaPlan) (t : Connection) (stmt : Resolved.Statement)
    (ordinary : stmt ≠ .begin ∧ stmt ≠ .commit ∧ stmt ≠ .rollback) (index : Nat)
    (run : StatementRun) (idle : t.state.snapshot.isSome = false) :
    (t.afterStep p.after run.counts (advanceRun index stmt t.state run)).state.snapshot.isSome = false := by
  have step : advanceWith index stmt t.state run.effect = t.state.publish index run.effect := by
    cases stmt <;> first | rfl | simp at ordinary
  have eq : t.state.snapshot = none := by cases h : t.state.snapshot <;> simp_all
  simp only [advanceRun, step]
  cases run.effect with
  | ok => exact idle
  | error pair =>
    obtain ⟨error, reached⟩ := pair
    simp only [SqlState.publish, SqlState.failed, SqlState.finish, eq]
    split <;> rfl

end Belay.Sqlite.Model.LayoutAssignment
