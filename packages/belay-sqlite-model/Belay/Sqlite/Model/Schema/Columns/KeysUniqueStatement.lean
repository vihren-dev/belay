import Belay.Sqlite.Model.Mutation.Ddl.ConstraintConditionLaws
import Belay.Sqlite.Model.Execution.Dispatch.KeysUniqueRowEngineLaws
import Belay.Sqlite.Model.Execution.Dispatch.ResolvedKeysUniqueWritesLaws
import Belay.Sqlite.Model.Mutation.Ddl.KeysUniqueCreateLaws
import Belay.Sqlite.Model.Execution.Dispatch.KeysUniqueAddColumnLaws
import Belay.Sqlite.Model.Execution.Dispatch.ResolvedStatementDropColumnLaws
import Belay.Sqlite.Model.Mutation.Ddl.DropColumnValidLaws

set_option doc.verso true

namespace Belay.Sqlite.Model

/-- For every rules, clock value, target, work, database, flag and algorithm: if the database
satisfies {name}`Database.KeysUnique`, the effect of {name}`rowsKeys` satisfies
{name}`Effect.Satisfies` for {name}`Database.KeysUnique`. Proof sketch: {name}`rowsKeys_keysUnique`. -/
theorem rowsKeys_effect_keysUnique (rules : Resolved.WriteRules) (clock : Int) (target : Nat) (work : RowWork)
    {database : Database} (unique : database.KeysUnique) (plain : Bool) (algorithm : Option ConflictAlgorithm) :
    (rowsKeys rules clock target work database plain algorithm).effect.Satisfies Database.KeysUnique :=
  Effect.satisfies_of_effectDatabase (rowsKeys_keysUnique rules clock target work unique plain algorithm)

end Belay.Sqlite.Model
