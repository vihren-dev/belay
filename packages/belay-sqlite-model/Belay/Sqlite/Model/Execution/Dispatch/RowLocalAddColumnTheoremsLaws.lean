module

public import Belay.Sqlite.Model.Catalog.TableMutationLaws
public import Belay.Sqlite.Model.Execution.Claims.EffectSatisfiesLaws
public import Belay.Sqlite.Model.Execution.Dispatch.StatementStep
public import Belay.Sqlite.Model.Mutation.Ddl.AddColumn
public import Belay.Sqlite.Model.Mutation.Ddl.AddColumnConditionsLaws
import Belay.Sqlite.Model.Mutation.Ddl.AddColumnLaws
import all Belay.Sqlite.Model.Execution.Claims.EffectSatisfiesLaws
import all Belay.Sqlite.Model.Execution.Dispatch.RowLocalAddColumnLaws
import all Belay.Sqlite.Model.Execution.Dispatch.StatementStep
import all Belay.Sqlite.Model.Execution.Dispatch.Step
import all Belay.Sqlite.Model.Execution.State.Outcome
import all Belay.Sqlite.Model.Execution.State.StatementRun

public section

set_option doc.verso true

/-! The theorems of the atoms "not null", "types fit" and "checks hold" (ADR 0022, D3, slice 3) for
ADD COLUMN. Each atom has the condition of {lit}`RowLocalAddColumn` for its own reading of the new
cell, and a table-level law, a database-level law, and the statement theorem. The conditions are
necessary: the examples of the slice ({lit}`RowLocalExamples`) show a database that satisfies the
atom before and not after ADD COLUMN, for each condition left out. -/

namespace Belay.Sqlite.Model

/-- For every atom, clock value, counters, parameter list, ADD COLUMN, column and database: if every table of
the database has the atom, and the atom holds for the table at the target with the column and
every added cell appended, the effect of {name}`runStatement` satisfies "every table has the atom"
({name}`Effect.Satisfies`): the database of a success and that of an error with
{name}`ExecutionError.constraintFail` have it, and any other error requires nothing. Proof
sketch: every error keeps the database, and a success is
{lit}`Database.addColumn` of an added cell ({name}`step_addColumn_cases`), which
{name}`Database.EachTable.addColumn` handles.
It holds for either value of the flag {lit}`refuses`: a refused addition keeps the database. -/
theorem runStatement_addColumn_rowLocal {atom : Table → Prop} (clock : Int) (counters : Counters) (parameters : List Value)
    (target : Nat) (column : CatalogColumn) (refuses : Bool) {database : Database} (every : database.EachTable atom)
    (appended : ∀ table value, database.table target = some table → AddedCell table column value →
      atom (table.appendColumns [(column, value)])) :
    (runStatement clock counters parameters (.addColumn target column refuses) database).effect.Satisfies
      fun after => after.EachTable atom := by
  simp only [runStatement]
  rcases step_addColumn_cases clock counters parameters target column refuses database with kept | ⟨table, value, found, added, eq⟩
  · exact Effect.satisfies_of_database every kept
  · refine Effect.satisfies_of_effectDatabase ?_
    show (effectDatabase _).EachTable atom
    rw [eq]
    exact every.addColumn target column value fun other present => by
      rw [found, Option.some.injEq] at present
      subst present
      exact appended table value found added

end Belay.Sqlite.Model
