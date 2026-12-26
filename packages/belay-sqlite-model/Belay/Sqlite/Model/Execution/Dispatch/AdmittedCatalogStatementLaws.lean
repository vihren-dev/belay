module

import Belay.Sqlite.Model.Execution.Dispatch.MaterializeLaws
public import Belay.Sqlite.Model.Execution.Claims.QueryEffectLaws
public import Belay.Sqlite.Model.Execution.Dispatch.StepSemantics
import Belay.Sqlite.Model.Mutation.Ddl.AddColumnLaws
import Belay.Sqlite.Model.Mutation.Writes.AdmittedEngineLaws
import Belay.Sqlite.Model.Resolution.Scope.StatementControlLaws
import all Belay.Sqlite.Model.Execution.Claims.QueryEffectLaws
import all Belay.Sqlite.Model.Execution.Dispatch.AdmittedRowsOnlyLaws
import all Belay.Sqlite.Model.Execution.Dispatch.AdmittedWriteReadinessLaws
import all Belay.Sqlite.Model.Execution.Dispatch.ForeignKeyEngineLaws
import all Belay.Sqlite.Model.Execution.Dispatch.InsertSelectOutcomeLaws
import all Belay.Sqlite.Model.Execution.Dispatch.KeysUniqueWriteLaws
import all Belay.Sqlite.Model.Execution.Dispatch.RowLocalInvariantLaws
import all Belay.Sqlite.Model.Execution.Dispatch.SchemaStatementLaws
import all Belay.Sqlite.Model.Execution.Dispatch.StepSemantics
import all Belay.Sqlite.Model.Execution.Dispatch.WriteExecution
import all Belay.Sqlite.Model.Execution.State.SqlState

import Belay.Sqlite.Model.Catalog.TableMutationLaws

import Belay.Sqlite.Model.Mutation.Ddl.SequenceChangeLaws

public section

set_option doc.verso true

/-! The statement theorem of the atom "catalog supported" (ADR 0022, D3, slice 4). Only the schema
statements change the catalog, and each of them changes it as {lit}`Resolved.Statement.applyCatalog`
says, so the catalog after a run is the catalog before or the one that this function gives. The row
engine and the plain writes keep the catalog. The theorem asks for a valid catalog after the schema
statement: the resolver facts of part 3 give it for the statements that the resolver makes. -/

namespace Belay.Sqlite.Model

variable {sourceImage : Database}

/-- For every read image, limits, clock value, counters, parameter list, resolved statement and database: if the
catalog of the database is valid under the limits ({name}`Catalog.Valid`), and the catalog that
{name}`Resolved.Statement.applyCatalog` gives for the statement is valid under the limits, the effect
of {name}`runStatement` satisfies "the catalog is valid under the limits" ({name}`Effect.Satisfies`):
the database of a success and that of an error with {name}`ExecutionError.constraintFail` have a valid
catalog, and any other error requires nothing. For a statement that is not CREATE, ADD COLUMN, RENAME or DROP,
the second condition is the first. The theorem has no condition on the support check
({name}`StatementRun.ready`) or on other atoms, and it covers every form of {name}`Resolved.Statement`.
Proof sketch: a run keeps the catalog, or CREATE, ADD COLUMN, RENAME and DROP give the catalog of
{lit}`applyCatalog`; the plain writes keep the catalog ({name}`Database.RowsOnlyAt.catalog`), and the
row engine keeps it ({name}`rowsKeys_satisfies`, {name}`dropKeys_holds` with {name}`catalogSupportedLaws`). -/
theorem runStatement_catalogSupported (limits : Limits) (clock : Int) (counters : Counters)
    (parameters : List Value) (statement : Resolved.Statement) {database : Database}
    (valid : database.catalog.Valid limits) (next : (statement.applyCatalog database.catalog).Valid limits) :
    (runStatement clock counters parameters statement database none sourceImage).effect.Satisfies
      fun after => after.catalog.Valid limits := by
  rw [Resolved.Statement.applyCatalog_eq] at next
  cases statement with
  | createTableAs =>
    apply materialized_own
    intro after copy
    rw [copy.frame.1]
    exact next
  | createTable target name table =>
    simp only [runStatement, step]
    split
    · apply Effect.satisfies_of_effectDatabase
      simpa only [effectDatabase, Database.catalog_createTableWithSequence] using next
    · exact Effect.satisfies_of_database valid rfl
  | createIndex target name index =>
    simp only [runStatement, step]
    split
    · split
      · exact Effect.satisfies_of_database valid rfl
      · split
        · exact Effect.satisfies_of_database valid rfl
        · exact Effect.satisfies_of_effectDatabase next
    · exact Effect.satisfies_of_database valid rfl
  | createView target name view =>
    simp only [runStatement, step]
    split
    · exact Effect.satisfies_of_effectDatabase next
    · exact Effect.satisfies_of_database valid rfl
  | createTrigger target name trigger =>
    simp only [runStatement, step]
    split
    · exact Effect.satisfies_of_effectDatabase next
    · exact Effect.satisfies_of_database valid rfl
  | addColumn target column refuses =>
    simp only [runStatement]
    rcases step_addColumn_cases clock counters parameters target column refuses database with kept | ⟨table, value, found, _, eq⟩
    · exact Effect.satisfies_of_database valid kept
    · refine Effect.satisfies_of_effectDatabase ?_
      show (effectDatabase _).catalog.Valid limits
      rw [eq, Database.extendColumn_catalog]
      exact next
  | dropColumn position index stored =>
    exact runStatement_dropColumn_satisfies clock counters parameters position index stored valid fun _ => by rwa [Database.dropColumn_catalog]
  | rewrite renamed =>
    exact runStatement_rewrite_satisfies clock counters parameters renamed valid fun _ => by
      rw [Database.renameWithSequence_eq, Database.editSequence_catalog]
      exact next
  | drop positions rules =>
    cases rules with
    | none =>
      simp only [runStatement, Option.map_none, StatementRun.withKeys, step]
      apply Effect.satisfies_of_effectDatabase
      change (database.dropWithSequence positions).catalog.Valid limits
      rw [Database.dropWithSequence_eq, Database.editSequence_catalog]
      rw [Database.drop_catalog]
      exact next
    | some rules =>
      simp only [runStatement, Option.map_some, StatementRun.withKeys]
      refine Effect.satisfies_of_effectDatabase
        (dropKeys_holds (catalogSupportedLaws limits) rules clock positions valid fun other same _ => ?_)
      rw [Database.drop_catalog]
      rw [same]
      exact next
  | begin => exact Effect.satisfies_of_database valid (runStatement_keeps_database clock counters parameters database _ (by simp))
  | commit => exact Effect.satisfies_of_database valid (runStatement_keeps_database clock counters parameters database _ (by simp))
  | rollback => exact Effect.satisfies_of_database valid (runStatement_keeps_database clock counters parameters database _ (by simp))
  | prepareError error =>
    exact Effect.satisfies_of_database valid (runStatement_keeps_database clock counters parameters database _ (by simp))
  | query query subqueries =>
    exact Effect.satisfies_of_database valid (runStatement_keeps_database clock counters parameters database _ (by simp))
  | setting setting on =>
    exact Effect.satisfies_of_database valid (runStatement_keeps_database clock counters parameters database _ (by simp))
  | insert target rows returning subqueries rules =>
    cases rules with
    | none =>
      exact Effect.satisfies_of_effectDatabase
        (((runStatement_plain_rowsOnly clock counters parameters _ database target
          (.inl ⟨rows, returning, subqueries, rfl⟩)).catalog).symm ▸ valid)
    | some rules =>
      simp only [runStatement, Option.map_some, StatementRun.withKeys]
      split
      · exact Effect.satisfies_of_database valid rfl
      · exact rowsKeys_satisfies (catalogSupportedLaws limits) rules clock target _ valid _ _
  | update target assignments filter returning subqueries rules =>
    cases rules with
    | none =>
      exact Effect.satisfies_of_effectDatabase
        (((runStatement_plain_rowsOnly clock counters parameters _ database target
          (.inr (.inl ⟨assignments, filter, returning, subqueries, rfl⟩))).catalog).symm ▸ valid)
    | some rules =>
      simp only [runStatement, Option.map_some, StatementRun.withKeys]
      split
      · exact Effect.satisfies_of_database valid rfl
      · exact rowsKeys_satisfies (catalogSupportedLaws limits) rules _ target _ valid _ _
  | upsert target rows clauses returning algorithm subqueries rules =>
    cases rules with
    | none =>
      exact Effect.satisfies_of_effectDatabase
        (((runStatement_plain_rowsOnly clock counters parameters _ database target
          (.inr (.inr (.inl ⟨rows, clauses, returning, algorithm, subqueries, rfl⟩)))).catalog).symm ▸ valid)
    | some rules =>
      simp only [runStatement, Option.map_some, StatementRun.withKeys]
      split
      · exact Effect.satisfies_of_database valid rfl
      · exact rowsKeys_satisfies (catalogSupportedLaws limits) rules clock target _ valid _ _
  | insertSelect target cells query clauses returning algorithm subqueries rules =>
    cases rules with
    | none =>
      exact runStatement_insertSelect_none_satisfies clock counters parameters target cells query clauses returning algorithm subqueries valid
        fun literals => Effect.satisfies_of_effectDatabase
          (((runStatement_plain_rowsOnly clock counters parameters _ database target
            (.inr (.inr (.inl ⟨literals, clauses, returning, algorithm, subqueries, rfl⟩)))).catalog).symm ▸ valid)
    | some rules =>
      exact runStatement_insertSelect_some_satisfies clock counters parameters target cells query clauses returning algorithm subqueries rules valid
        fun _ _ _ plain conflict => rowsKeys_satisfies (catalogSupportedLaws limits) rules clock target _ valid plain conflict
  | delete target filter returning subqueries rules =>
    cases rules with
    | none =>
      exact Effect.satisfies_of_effectDatabase
        (((runStatement_plain_rowsOnly clock counters parameters _ database target
          (.inr (.inr (.inr ⟨filter, returning, subqueries, rfl⟩)))).catalog).symm ▸ valid)
    | some rules =>
      simp only [runStatement, Option.map_some, StatementRun.withKeys]
      split
      · exact Effect.satisfies_of_database valid rfl
      · exact rowsKeys_satisfies (catalogSupportedLaws limits) rules _ target _ valid _ _

end Belay.Sqlite.Model
