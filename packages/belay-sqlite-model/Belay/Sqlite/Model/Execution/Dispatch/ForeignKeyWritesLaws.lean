module

public import Belay.Sqlite.Model.Execution.Dispatch.ForeignKeyWrites
import all Belay.Sqlite.Model.Execution.Dispatch.ForeignKeyWrites
import Belay.Sqlite.Model.Catalog.DropShapeLaws
import Belay.Sqlite.Model.Mutation.ForeignKeys.EngineResultLaws

public section

set_option doc.verso true

/-! Properties of statement runs that use the row engine for foreign-key checking. -/

namespace Belay.Sqlite.Model

/-- For every input database, table, flag, result and database: if the run ({name}`keyRun`)
succeeds with the database, the database has the input's catalog. Proof sketch: the success is
the state's rows over the input catalog ({name}`KeyState.database`). -/
theorem keyRun_ok_catalog {input result : Database} {target : Nat} {plain : Bool}
    {outcome : Except KeyStop KeyState}
    (ok : (keyRun input target plain outcome).effect = .ok result) : result.catalog = input.catalog := by
  unfold keyRun at ok
  repeat' split at ok
  all_goals cases ok <;> exact KeyState.database_catalog _ _

/-- For every database, positions, rules and result: if DROP TABLE with foreign keys
({name}`dropKeys`) succeeds, the result's catalog is the input catalog without the objects at the
positions, as for the plain DROP. Proof sketch: the DELETE keeps the catalog
({name}`keyRun_ok_catalog`) and {name}`Database.drop` removes the objects. -/
theorem dropKeys_ok_catalog {database result : Database} {rules : Resolved.WriteRules} {clock : Int}
    {positions : List Nat} (ok : (dropKeys rules clock positions database).effect = .ok result) :
    result.catalog = database.catalog.drop positions := by
  unfold dropKeys at ok
  split at ok
  · simp only [] at ok
    split at ok
    · rename_i after deleted
      cases ok
      simp only [Database.drop_catalog, keyRun_ok_catalog deleted]
    · rename_i failed
      rw [failed] at ok
      cases ok
  · cases ok; exact Database.drop_catalog _ _

end Belay.Sqlite.Model
