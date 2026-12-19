import Belay.Sqlite.Model.Mutation.Writes.KeysUniqueFactsLaws
import Belay.Sqlite.Model.Schema.Writes.RowEngineWrites
import Belay.Sqlite.Model.Schema.Writes.KeysUniqueUpsert
import Belay.Sqlite.Model.Mutation.Ddl.KeysUniqueDropLaws

set_option doc.verso true

namespace Belay.Sqlite.Model

/-- For every rules, clock value, target, work, database, flag and algorithm: if the database
satisfies {name}`Database.KeysUnique`, the database of the effect of {name}`rowsKeys` satisfies
it. Proof sketch: {name}`rowsKeys_holds` for {name}`keysUniqueFacts`. -/
theorem rowsKeys_keysUnique (rules : Resolved.WriteRules) (clock : Int) (target : Nat) (work : RowWork)
    {database : Database} (unique : database.KeysUnique) (plain : Bool) (algorithm : Option ConflictAlgorithm) :
    (effectDatabase (rowsKeys rules clock target work database plain algorithm).effect).KeysUnique :=
  rowsKeys_holds keysUniqueFacts.laws rules clock target work unique plain algorithm

/-- For every rules, clock value, positions and database: if the database satisfies
{name}`Database.KeysUnique` and its catalog meets the condition of DROP at the positions
({name}`Catalog.DropCondition`), the database of the effect of {name}`dropKeys` satisfies it.
Proof sketch: {name}`dropKeys_holds` for {name}`keysUniqueFacts`, with
{name}`Database.KeysUnique.drop` after the DELETE, whose catalog is the input catalog. -/
theorem dropKeys_keysUnique (rules : Resolved.WriteRules) (clock : Int) (positions : List Nat)
    {database : Database} (unique : database.KeysUnique) (condition : database.catalog.DropCondition positions) :
    (effectDatabase (dropKeys rules clock positions database).effect).KeysUnique :=
  dropKeys_holds keysUniqueFacts.laws rules clock positions unique
    fun _ same kept => Database.KeysUnique.drop kept (same ▸ condition)

end Belay.Sqlite.Model
