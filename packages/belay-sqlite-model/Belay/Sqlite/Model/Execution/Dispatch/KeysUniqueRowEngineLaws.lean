module

public import Belay.Sqlite.Model.Catalog.DropKeyLaws
public import Belay.Sqlite.Model.Execution.Dispatch.ForeignKeyWrites
import Belay.Sqlite.Model.Mutation.Ddl.KeysUniqueDropLaws
import Belay.Sqlite.Model.Mutation.Writes.KeysUniqueFactsLaws
import all Belay.Sqlite.Model.Execution.Dispatch.ForeignKeyWrites
import all Belay.Sqlite.Model.Execution.Dispatch.KeysUniqueUpsertLaws
import all Belay.Sqlite.Model.Execution.Dispatch.RowEngineWritesLaws
import all Belay.Sqlite.Model.Execution.State.KeyRun
import all Belay.Sqlite.Model.Execution.State.Outcome

public section

set_option doc.verso true

namespace Belay.Sqlite.Model

/-- For every rules, clock value, target, work, database, flag and algorithm: if the database
satisfies {name}`Database.KeysUnique`, the database of the effect of {name}`rowsKeys` satisfies
it. Proof sketch: {name}`rowsKeys_holds` for {name}`keysUniqueFacts`. -/
theorem rowsKeys_keysUnique (rules : Resolved.WriteRules) (clock : Int) (target : Nat) (work : RowWork)
    {database : Database} (unique : database.KeysUnique) (plain : Bool) (algorithm : Option ConflictAlgorithm) :
    (effectDatabase (rowsKeys rules clock target work database plain algorithm).effect).KeysUnique :=
  (Database.keysUnique_iff_every _).mpr <| rowsKeys_holds keysUniqueFacts.laws rules clock target work ((Database.keysUnique_iff_every _).mp unique) plain algorithm

/-- For every rules, clock value, positions and database: if the database satisfies
{name}`Database.KeysUnique` and its catalog meets the condition of DROP at the positions
({name}`Catalog.DropCondition`), the database of the effect of {name}`dropKeys` satisfies it.
Proof sketch: {name}`dropKeys_holds` for {name}`keysUniqueFacts`, with
{name}`Database.KeysUnique.drop` after the DELETE, whose catalog is the input catalog. -/
theorem dropKeys_keysUnique (rules : Resolved.WriteRules) (clock : Int) (positions : List Nat)
    {database : Database} (unique : database.KeysUnique) (condition : database.catalog.DropCondition positions) :
    (effectDatabase (dropKeys rules clock positions database).effect).KeysUnique :=
  (Database.keysUnique_iff_every _).mpr <| dropKeys_holds keysUniqueFacts.laws rules clock positions ((Database.keysUnique_iff_every _).mp unique)
    fun _ same kept => (Database.keysUnique_iff_every _).mp <| Database.KeysUnique.drop ((Database.keysUnique_iff_every _).mpr kept) (same ▸ condition)

end Belay.Sqlite.Model
