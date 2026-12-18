module

public import Belay.Sqlite.Model.Catalog.KeyReadLaws
public import Belay.Sqlite.Model.Execution.Claims.EffectSatisfiesLaws
public import Belay.Sqlite.Model.Execution.Dispatch.StatementStep
public import Belay.Sqlite.Model.Mutation.Writes.DatabaseConstraints
import Belay.Sqlite.Model.Mutation.Ddl.AddColumnKeyLaws
import all Belay.Sqlite.Model.Execution.Claims.EffectSatisfiesLaws
import all Belay.Sqlite.Model.Execution.Dispatch.StatementStep
import all Belay.Sqlite.Model.Execution.Dispatch.Step
import all Belay.Sqlite.Model.Execution.State.Outcome
import all Belay.Sqlite.Model.Execution.State.StatementRun

public section

set_option doc.verso true

/-! The theorem of the atom "keys unique" (ADR 0022, D3, slice 2) for ADD COLUMN. ADD COLUMN
appends a cell to each row of its table. The atom holds after it when each row has one cell for
each old column and each unique key of the table reads only the old columns: then each key has
the same value on a row before and after, and the keys of the catalog do not change. The task
file of the slice gives a counterexample for each of the two conditions. -/

namespace Belay.Sqlite.Model

/-- For every clock value, counters, parameter list, ADD COLUMN and database: if the database satisfies
{name}`Database.KeysUnique` and meets the condition of ADD COLUMN at the target
({name}`Database.AddColumnCondition`), the effect of {name}`runStatement` satisfies
{name}`Effect.Satisfies` for {name}`Database.KeysUnique`. It assumes nothing about the support check. Proof sketch: every error
keeps the database, and a success is {name}`Database.KeysUnique.addColumn`.
It holds for either value of the flag {lit}`refuses`: a refused addition keeps the database. -/
theorem runStatement_addColumn_keysUnique (clock : Int) (counters : Counters) (parameters : List Value) (target : Nat)
    (column : CatalogColumn) (refuses : Bool) {database : Database} (unique : database.KeysUnique)
    (condition : database.AddColumnCondition target) :
    (runStatement clock counters parameters (.addColumn target column refuses) database).effect.Satisfies Database.KeysUnique := by
  simp only [runStatement, step]
  repeat' split
  all_goals first
    | exact Effect.satisfies_of_effectDatabase (unique.addColumn condition _ _)
    | exact Effect.satisfies_of_database unique rfl

end Belay.Sqlite.Model
