module

public import Belay.Sqlite.Model.Catalog.ParentSchemaLaws
public import Belay.Sqlite.Model.Execution.Claims.ForeignKeyStatements
public import Belay.Sqlite.Model.Execution.Claims.QueryEffectLaws
public import Belay.Sqlite.Model.Execution.Dispatch.StepSemantics
public import Belay.Sqlite.Model.Query.Calm.ReferenceLaws
import Belay.Sqlite.Model.Mutation.Ddl.DropColumnDatabaseLaws
import Belay.Sqlite.Model.Mutation.Ddl.OutlineForeignKeyLaws
import all Belay.Sqlite.Model.Execution.Claims.ForeignKeyDdlConditions
import all Belay.Sqlite.Model.Execution.Claims.ForeignKeyDdlLaws
import all Belay.Sqlite.Model.Execution.Claims.ForeignKeyStatements
import all Belay.Sqlite.Model.Execution.Claims.QueryEffectLaws
import Belay.Sqlite.Model.Execution.Dispatch.MaterializeForeignKeyLaws
import all Belay.Sqlite.Model.Execution.Dispatch.AdmittedRowsOnlyLaws
import all Belay.Sqlite.Model.Execution.Dispatch.ForeignKeyAddColumnLaws
import all Belay.Sqlite.Model.Execution.Dispatch.ForeignKeyCreateLaws
import all Belay.Sqlite.Model.Execution.Dispatch.ForeignKeyDropLaws
import all Belay.Sqlite.Model.Execution.Dispatch.ForeignKeySelectedStatementLaws
import all Belay.Sqlite.Model.Execution.Dispatch.InsertSelectOutcomeLaws
import all Belay.Sqlite.Model.Execution.Dispatch.KeysUniqueWriteLaws
import all Belay.Sqlite.Model.Execution.Dispatch.ResolvedForeignKeyDdlSelectedLaws
import all Belay.Sqlite.Model.Execution.Dispatch.SchemaStatementLaws
import all Belay.Sqlite.Model.Execution.Dispatch.StepSemantics
import all Belay.Sqlite.Model.Execution.Dispatch.WriteExecution
import all Belay.Sqlite.Model.Execution.Frame.CounterExtensionLaws
import all Belay.Sqlite.Model.Execution.State.SqlState

import Belay.Sqlite.Model.Mutation.Ddl.SequenceChangeLaws

public section

set_option doc.verso true

namespace Belay.Sqlite.Model

/-- For every clock, counters, parameters and input with selected row references, a
statement meeting its FK conditions retains that row fact on success and partial FAIL.
Other error carriers impose nothing here; SQL restores the input or saved snapshot.
Proof sketch: plain writes use the outside-footprint frame. Enforced writes use the actual
row-engine theorem, and UPDATE derives complete coverage from its assignment constructor.
Nonwriting forms keep the input database; the schema forms use their selected-mapping laws. -/
theorem runStatement_rowReferences {profile : Profile} (clock : Int) (counters : Counters) (parameters : List Value)
    (statement : Resolved.Statement) {database : Database}
    (holds : database.RowReferencesHold database.catalog.foreignKeyMapping)
    (condition : statement.ForeignKeyRowsCondition profile database) :
    (runStatement clock counters parameters statement database).effect.Satisfies
      (fun result => result.RowReferencesHold result.catalog.foreignKeyMapping) := by
  cases statement with
  | createTableAs => exact materialized_own fun _ copy => copy.rowReferences holds condition
  | createTable _ name shape =>
    exact runStatement_create_rowReferencesSelected clock counters parameters _ {name, entry := .table shape} rfl holds condition
  | createIndex _ name index =>
    exact runStatement_create_rowReferencesSelected clock counters parameters _ {name, entry := .index index} rfl holds condition
  | createTrigger _ name trigger =>
    exact runStatement_create_rowReferencesSelected clock counters parameters _ {name, entry := .trigger trigger} rfl holds condition
  | createView _ name view =>
    exact runStatement_create_rowReferencesSelected clock counters parameters _ {name, entry := .view view} rfl holds condition
  | addColumn target column refuses =>
    exact runStatement_addColumn_rowReferencesSelected clock counters parameters target column refuses holds condition
  | drop positions rules =>
    cases rules with
    | none => exact runStatement_drop_rowReferencesSelected clock counters parameters positions holds condition.1 condition.2
    | some rules =>
      obtain ⟨ready, conditions, frames⟩ := condition
      exact runStatement_drop_enforced_rowReferences rules clock counters parameters positions ready holds conditions
        (frames.1 clock) frames.2
  | dropColumn position index stored =>
    exact runStatement_dropColumn_satisfies clock counters parameters position index stored holds fun runs =>
      by rw [Database.dropColumn_catalog]; exact holds.dropColumn runs
  | rewrite renamed =>
    exact runStatement_rewrite_satisfies clock counters parameters renamed holds fun same => by
      rw [Database.renameWithSequence_eq]
      exact Database.editSequence_references _ _ (holds.of_outline same condition)
  | begin | commit | rollback | prepareError | query | setting =>
    apply Effect.satisfies_of_database (property := fun result => result.RowReferencesHold result.catalog.foreignKeyMapping) holds
    apply runStatement_keeps_database
    simp
  | insert target rows returning subqueries rules =>
    cases rules with
    | none =>
      apply Effect.satisfies_of_effectDatabase
      exact holds.rowsOnlyAt condition
        (runStatement_plain_rowsOnly clock counters parameters _ database target (.inl ⟨rows, returning, subqueries, rfl⟩))
    | some value =>
      obtain ⟨ready, facts⟩ := condition
      simp only [runStatement, Option.map_some, StatementRun.withKeys]
      split
      · exact Effect.satisfies_of_database (property := fun result => result.RowReferencesHold result.catalog.foreignKeyMapping) holds rfl
      · exact rowsKeys_rowReferences value clock target _ ready holds facts.enforced facts.comparisons
          facts.programs facts.actions facts.before (by rw [RowWork.foreignKeySafe_iff]; trivial) _ _
  | upsert target rows clauses returning algorithm subqueries rules =>
    cases rules with
    | none =>
      apply Effect.satisfies_of_effectDatabase
      exact holds.rowsOnlyAt condition
        (runStatement_plain_rowsOnly clock counters parameters _ database target
          (.inr (.inr (.inl ⟨rows, clauses, returning, algorithm, subqueries, rfl⟩))))
    | some value =>
      obtain ⟨ready, facts⟩ := condition
      simp only [runStatement, Option.map_some, StatementRun.withKeys]
      split
      · exact Effect.satisfies_of_database (property := fun result => result.RowReferencesHold result.catalog.foreignKeyMapping) holds rfl
      · exact rowsKeys_rowReferences value clock target _ ready holds facts.enforced facts.comparisons
          facts.programs facts.actions facts.before (by rw [RowWork.foreignKeySafe_iff]; trivial) _ _
  | insertSelect target cells query clauses returning algorithm subqueries rules =>
    cases rules with
    | none =>
      exact runStatement_insertSelect_none_satisfies clock counters parameters target cells query clauses returning algorithm
        subqueries holds fun literals => by
          apply Effect.satisfies_of_effectDatabase
          exact holds.rowsOnlyAt condition
            (runStatement_plain_rowsOnly clock counters parameters _ database target
              (.inr (.inr (.inl ⟨literals, clauses, returning, algorithm, subqueries, rfl⟩))))
    | some value =>
      obtain ⟨ready, facts⟩ := condition
      exact runStatement_insertSelect_some_satisfies clock counters parameters target cells query clauses returning algorithm
        subqueries value holds fun _ _ _ plain conflict => rowsKeys_rowReferences value clock target _ ready holds
          facts.enforced facts.comparisons facts.programs facts.actions facts.before (by rw [RowWork.foreignKeySafe_iff]; trivial) plain conflict
  | delete target filter returning subqueries rules =>
    cases rules with
    | none =>
      apply Effect.satisfies_of_effectDatabase
      exact holds.rowsOnlyAt condition
        (runStatement_plain_rowsOnly clock counters parameters _ database target
          (.inr (.inr (.inr ⟨filter, returning, subqueries, rfl⟩))))
    | some value =>
      obtain ⟨ready, facts⟩ := condition
      simp only [runStatement, Option.map_some, StatementRun.withKeys]
      split
      · exact Effect.satisfies_of_database (property := fun result => result.RowReferencesHold result.catalog.foreignKeyMapping) holds rfl
      · exact rowsKeys_rowReferences value _ target _ ready holds facts.enforced facts.comparisons
          facts.programs facts.actions facts.before (by rw [RowWork.foreignKeySafe_iff]; trivial) _ _
  | update target assignments filter returning subqueries rules =>
    cases rules with
    | none =>
      apply Effect.satisfies_of_effectDatabase
      exact holds.rowsOnlyAt condition
        (runStatement_plain_rowsOnly clock counters parameters _ database target
          (.inr (.inl ⟨assignments, filter, returning, subqueries, rfl⟩)))
    | some value =>
      obtain ⟨ready, facts, changes⟩ := condition
      simp only [runStatement, Option.map_some, StatementRun.withKeys]
      split
      · exact Effect.satisfies_of_database (property := fun result => result.RowReferencesHold result.catalog.foreignKeyMapping) holds rfl
      · rename_i table found
        exact rowsKeys_rowReferences value _ target _ ready holds facts.enforced facts.comparisons
          facts.programs facts.actions facts.before
          (by rw [RowWork.foreignKeySafe_iff]; simp only [LiteralData.assign_eq]; exact changes.work table.shape (Database.tableAt_of_table found) _ (·.values)) _ _

/-! Parent-schema compatibility and both atoms together, through every resolved statement, for the
mapping that the catalog selects. A schema statement changes the catalog, so a fixed mapping cannot
describe the database after it; the selected mapping can. -/

/-- For every profile, clock, counters, parameters, statement and database with both atoms under
the selected mapping: if the statement meets {name}`Resolved.Statement.ForeignKeyAtomsCondition`,
every success and partial FAIL has both atoms under the mapping that its own catalog selects.
Other error carriers require nothing. Proof sketch: a schema statement uses its combined law;
every other form uses the row law and the schema law above. -/
theorem runStatement_foreignKeyAtomsSelected (profile : Profile) (clock : Int) (counters : Counters)
    (parameters : List Value) (statement : Resolved.Statement) {database : Database}
    (holds : database.ParentSchemasCompatible database.catalog.foreignKeyMapping ∧
      database.RowReferencesHold database.catalog.foreignKeyMapping)
    (condition : statement.ForeignKeyAtomsCondition profile database) :
    (runStatement clock counters parameters statement database).effect.Satisfies
      (fun after => after.ParentSchemasCompatible after.catalog.foreignKeyMapping ∧
        after.RowReferencesHold after.catalog.foreignKeyMapping) := by
  have written (rows : statement.ForeignKeyRowsCondition profile database) (schema : statement.ForeignKeySchemaCondition database) :
      (runStatement clock counters parameters statement database).effect.Satisfies
        (fun after => after.ParentSchemasCompatible after.catalog.foreignKeyMapping ∧
          after.RowReferencesHold after.catalog.foreignKeyMapping) := fun after kept =>
    ⟨runStatement_parentSchemasCompatibleSelected clock counters parameters statement holds.1 schema after kept,
      runStatement_rowReferences clock counters parameters statement holds.2 rows after kept⟩
  cases statement with
  | createTableAs =>
    exact materialized_own fun _ copy =>
      ⟨copy.parentSchemas holds.1, copy.rowReferences holds.2 (holds.1.createKeepsSelection _)⟩
  | createTable _ name shape =>
    exact runStatement_create_foreignKeyAtoms clock counters parameters _ {name, entry := .table shape} rfl holds
      ((Catalog.CreateLocatesNewKeys_iff database.catalog {name, entry := .table shape}).mp condition)
  | createIndex _ name index =>
    exact runStatement_create_foreignKeyAtoms clock counters parameters _ {name, entry := .index index} rfl holds
      (fun _ entry => nomatch entry)
  | createTrigger _ name trigger =>
    exact runStatement_create_foreignKeyAtoms clock counters parameters _ {name, entry := .trigger trigger} rfl holds
      (fun _ entry => nomatch entry)
  | createView _ name view =>
    exact runStatement_create_foreignKeyAtoms clock counters parameters _ {name, entry := .view view} rfl holds
      (fun _ entry => nomatch entry)
  | addColumn target column refuses =>
    exact runStatement_addColumn_foreignKeyAtoms clock counters parameters target column refuses holds
      condition.1.wide condition.1.declared condition.1.below
      ((Catalog.AddColumnLocatesNewKeys_iff database.catalog target column).mp condition.2) condition.1.newKeys
  | drop positions rules =>
    cases rules with
    | none =>
      exact runStatement_drop_foreignKeyAtoms clock counters parameters positions holds
        (fun child table found kept key declared =>
          ((Catalog.DropKeepsSelection_iff database.catalog positions).mp condition.1)
            child table.shape (Database.tableAt_of_table found) kept key declared)
        (fun child table found kept key declared =>
          ((Catalog.DropKeepsParents_iff database.catalog positions).mp condition.2)
            child table.shape (Database.tableAt_of_table found) kept key declared)
    | some rules =>
      obtain ⟨ready, conditions, selection, parents⟩ := condition
      exact runStatement_drop_enforced_foreignKeyAtoms rules clock counters parameters positions ready holds conditions
        ((Catalog.DropKeepsSelection_iff database.catalog positions).mp selection)
        ((Catalog.DropKeepsParents_iff database.catalog positions).mp parents)
  | dropColumn position index stored =>
    exact runStatement_dropColumn_satisfies clock counters parameters position index stored holds fun runs =>
      by rw [Database.dropColumn_catalog]; exact ⟨holds.1.dropColumn runs, holds.2.dropColumn runs⟩
  | rewrite renamed =>
    exact runStatement_rewrite_satisfies clock counters parameters renamed holds fun same => by
      rw [Database.renameWithSequence_eq]
      refine ⟨?_, Database.editSequence_references _ _ (holds.2.of_outline same condition)⟩
      rw [Database.editSequence_catalog]
      exact (holds.1.of_outline same condition).catalog_eq (Database.editSequence_catalog _ _)
  | begin | commit | rollback | insert | update | upsert | insertSelect | delete | prepareError | query | setting =>
    exact written condition trivial

end Belay.Sqlite.Model
