module

public import Belay.Sqlite.Model.Catalog.TableMutationLaws
public import Belay.Sqlite.Model.Execution.Claims.EffectSatisfiesLaws
public import Belay.Sqlite.Model.Execution.Dispatch.StatementStep
public import Belay.Sqlite.Model.Mutation.Writes.UpsertConstraintLaws
import Belay.Sqlite.Model.Catalog.TableMutationLaws
import Belay.Sqlite.Model.Catalog.CatalogLookupLaws
import all Belay.Sqlite.Model.Execution.Claims.EffectSatisfiesLaws
import all Belay.Sqlite.Model.Execution.Dispatch.StatementStep
import all Belay.Sqlite.Model.Execution.Dispatch.Step
import all Belay.Sqlite.Model.Execution.State.Outcome
import all Belay.Sqlite.Model.Execution.State.StatementRun

public section

set_option doc.verso true

/-! Effects of CREATE statements on properties that depend only on each table. -/

namespace Belay.Sqlite.Model

/-- For every atom, clock value, counters, parameter list, CREATE TABLE and database: if the atom is a
{name}`RowLocalAtom` and every table of the database has it, the effect of {name}`runStatement`
satisfies "every table has the atom" ({name}`Effect.Satisfies`): the database of a success and that
of an error with {name}`ExecutionError.constraintFail` have it, and any other error requires
nothing. The new table has no rows. Proof
sketch: {name}`Database.EachTable.appendEmpty`; every error keeps the database. -/
theorem runStatement_createTable_rowLocal {atom : Table → Prop} (rowLocal : RowLocalAtom atom) (clock : Int)
    (counters : Counters) (parameters : List Value) (target : Nat) (name : Identifier) (shape : CatalogTable) {database : Database}
    (every : database.EachTable atom) :
    (runStatement clock counters parameters (.createTable target name shape) database).effect.Satisfies
      fun after => after.EachTable atom := by
  simp only [runStatement, step, Catalog.createTable_eq]
  split
  · rename_i fits
    simp only [Bool.and_eq_true, beq_iff_eq] at fits
    exact Effect.satisfies_of_effectDatabase (every.appendEmpty rowLocal.toTableAtom fits.2 _)
  · exact Effect.satisfies_of_database every rfl

/-- For every atom, clock value, counters, parameter list, CREATE VIEW and database: if the atom is a
{name}`RowLocalAtom` and every table of the database has it, the effect of {name}`runStatement`
satisfies "every table has the atom" ({name}`Effect.Satisfies`): the database of a success and that
of an error with {name}`ExecutionError.constraintFail` have it, and any other error requires
nothing. A view has no rows. Proof sketch:
{name}`Database.EachTable.appendEmpty`; every error keeps the database. -/
theorem runStatement_createView_rowLocal {atom : Table → Prop} (rowLocal : RowLocalAtom atom) (clock : Int)
    (counters : Counters) (parameters : List Value) (target : Nat) (name : Identifier) (view : CatalogView) {database : Database}
    (every : database.EachTable atom) :
    (runStatement clock counters parameters (.createView target name view) database).effect.Satisfies
      fun after => after.EachTable atom := by
  simp only [runStatement, step, Catalog.createView_eq]
  split
  · rename_i fits
    simp only [Bool.and_eq_true, beq_iff_eq] at fits
    exact Effect.satisfies_of_effectDatabase (every.appendEmpty rowLocal.toTableAtom fits.2 _)
  · exact Effect.satisfies_of_database every rfl

/-- For every atom, clock value, counters, parameter list, CREATE TRIGGER and database: if the atom is a
{name}`RowLocalAtom` and every table of the database has it, the effect of {name}`runStatement`
satisfies "every table has the atom" ({name}`Effect.Satisfies`): the database of a success and that
of an error with {name}`ExecutionError.constraintFail` have it, and any other error requires
nothing. A trigger has no rows. Proof sketch:
{name}`Database.EachTable.appendEmpty`; every error keeps the database. -/
theorem runStatement_createTrigger_rowLocal {atom : Table → Prop} (rowLocal : RowLocalAtom atom) (clock : Int)
    (counters : Counters) (parameters : List Value) (target : Nat) (name : Identifier) (trigger : CatalogTrigger) {database : Database}
    (every : database.EachTable atom) :
    (runStatement clock counters parameters (.createTrigger target name trigger) database).effect.Satisfies
      fun after => after.EachTable atom := by
  simp only [runStatement, step, Catalog.createTrigger_eq]
  split
  · rename_i fits
    simp only [Bool.and_eq_true, beq_iff_eq] at fits
    exact Effect.satisfies_of_effectDatabase (every.appendEmpty rowLocal.toTableAtom fits.2 _)
  · exact Effect.satisfies_of_database every rfl

/-- For every atom, clock value, counters, parameter list, CREATE INDEX and database: if the atom is a
{name}`RowLocalAtom` and every table of the database has it, the effect of {name}`runStatement`
satisfies "every table has the atom" ({name}`Effect.Satisfies`): the database of a success and that
of an error with {name}`ExecutionError.constraintFail` have it, and any other error requires
nothing. An index has no rows and changes no table. Proof sketch:
{name}`Database.EachTable.appendEmpty`; every error keeps the database. -/
theorem runStatement_createIndex_rowLocal {atom : Table → Prop} (rowLocal : RowLocalAtom atom) (clock : Int)
    (counters : Counters) (parameters : List Value) (target : Nat) (name : Identifier) (index : CatalogIndex) {database : Database}
    (every : database.EachTable atom) :
    (runStatement clock counters parameters (.createIndex target name index) database).effect.Satisfies
      fun after => after.EachTable atom := by
  simp only [runStatement, step, Catalog.createIndex_eq]
  split
  · rename_i fits
    simp only [Bool.and_eq_true, beq_iff_eq] at fits
    split
    · exact Effect.satisfies_of_database every rfl
    · split
      · exact Effect.satisfies_of_database every rfl
      · exact Effect.satisfies_of_effectDatabase (every.appendEmpty rowLocal.toTableAtom fits.2 _)
  · exact Effect.satisfies_of_database every rfl

end Belay.Sqlite.Model
