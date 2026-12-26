module

public import Belay.Sqlite.Model.Catalog.ParentSchemaLaws
public import Belay.Sqlite.Model.Execution.Claims.ForeignKeyStatements
public import Belay.Sqlite.Model.Execution.Claims.QueryEffectLaws
public import Belay.Sqlite.Model.Execution.Claims.RunHoldsLaws
public import Belay.Sqlite.Model.Execution.Dispatch.StepSemantics
import Belay.Sqlite.Model.Mutation.Ddl.DropColumnDatabaseLaws
import Belay.Sqlite.Model.Mutation.Ddl.OutlineForeignKeyLaws
import all Belay.Sqlite.Model.Execution.Claims.ForeignKeyRunLaws
import all Belay.Sqlite.Model.Execution.Claims.ForeignKeyStatements
import all Belay.Sqlite.Model.Execution.Claims.QueryEffectLaws
import all Belay.Sqlite.Model.Execution.Claims.RunHoldsLaws
import Belay.Sqlite.Model.Execution.Dispatch.MaterializeForeignKeyLaws
import all Belay.Sqlite.Model.Execution.Dispatch.ForeignKeyAddColumnLaws
import all Belay.Sqlite.Model.Execution.Dispatch.ForeignKeySchemaLaws
import all Belay.Sqlite.Model.Execution.Dispatch.ResolvedForeignKeyDdlSelectedLaws
import all Belay.Sqlite.Model.Execution.Dispatch.SchemaStatementLaws
import all Belay.Sqlite.Model.Execution.Dispatch.StepSemantics
import all Belay.Sqlite.Model.Execution.Frame.StatementKeepsLaws
import all Belay.Sqlite.Model.Execution.State.SqlState

import Belay.Sqlite.Model.Mutation.Ddl.SequenceChangeLaws

public section

set_option doc.verso true

namespace Belay.Sqlite.Model

/-- For every clock, counters, parameters, statement and database with compatible parent schemas
under the selected mapping: if the statement meets {name}`Resolved.Statement.ForeignKeySchemaCondition`,
every success and partial FAIL has compatible parent schemas under the mapping that its own catalog
selects. Other error carriers require nothing; SQL restores the input or its snapshot. Stored rows
and enforcement are unrestricted. Proof sketch: a schema statement uses its separate law; every other
form retains the catalog, so its law for a fixed mapping applies and the fixed mapping is the
selected one ({name}`Database.ParentSchemasCompatible.selected`). -/
theorem runStatement_parentSchemasCompatibleSelected (clock : Int) (counters : Counters)
    (parameters : List Value) (statement : Resolved.Statement) {database : Database}
    (holds : database.ParentSchemasCompatible database.catalog.foreignKeyMapping)
    (condition : statement.ForeignKeySchemaCondition database) :
    (runStatement clock counters parameters statement database).effect.Satisfies
      (fun after => after.ParentSchemasCompatible after.catalog.foreignKeyMapping) := by
  have retained (met : statement.KeepsParentSchema) :
      (runStatement clock counters parameters statement database).effect.Satisfies
        (fun after => after.ParentSchemasCompatible after.catalog.foreignKeyMapping) :=
    fun after kept => (runStatement_parentSchemasCompatible _ clock counters parameters statement holds met after kept).selected
  cases statement with
  | createTableAs => exact materialized_own fun _ copy => copy.parentSchemas holds
  | createTable _ name shape =>
    exact runStatement_create_parentSchemasCompatibleSelected clock counters parameters _ {name, entry := .table shape}
      rfl holds condition.1 condition.2
  | createIndex _ name index =>
    exact runStatement_create_parentSchemasCompatibleSelected clock counters parameters _ {name, entry := .index index}
      rfl holds condition ((Catalog.CreateLocatesNewKeys_iff _ _).mpr fun _ entry => nomatch entry)
  | createTrigger _ name trigger =>
    exact runStatement_create_parentSchemasCompatibleSelected clock counters parameters _
      {name, entry := .trigger trigger} rfl holds condition ((Catalog.CreateLocatesNewKeys_iff _ _).mpr fun _ entry => nomatch entry)
  | createView _ name view =>
    exact runStatement_create_parentSchemasCompatibleSelected clock counters parameters _
      {name, entry := .view view} rfl holds condition ((Catalog.CreateLocatesNewKeys_iff _ _).mpr fun _ entry => nomatch entry)
  | addColumn target column refuses =>
    exact runStatement_addColumn_parentSchemasCompatibleSelected clock counters parameters target column refuses
      holds condition.1 condition.2
  | drop positions rules =>
    exact runStatement_drop_parentSchemasCompatibleSelected clock counters parameters positions rules holds condition
  | dropColumn position index stored =>
    exact runStatement_dropColumn_satisfies clock counters parameters position index stored holds fun runs =>
      by rw [Database.dropColumn_catalog]; exact holds.dropColumn runs
  | rewrite renamed =>
    exact runStatement_rewrite_satisfies clock counters parameters renamed holds fun same => by
      rw [Database.renameWithSequence_eq]
      generalize h : ({database with catalog := renamed} : Database) = next
      rw [Database.editSequence_catalog]
      apply Database.ParentSchemasCompatible.catalog_eq _ (Database.editSequence_catalog _ _)
      subst next
      exact holds.of_outline same condition
  | begin | commit | rollback | insert | update | upsert | insertSelect | delete | prepareError | query | setting => exact retained trivial

/-- For every database, parent-schema compatibility under the mapping that its catalog selects
is kept by every statement that meets {name}`Resolved.Statement.ForeignKeySchemaCondition`.
Proof sketch: specialize the statement theorem. -/
theorem parentSchemasCompatibleSelectedKeeps :
    StatementKeeps (fun database => database.ParentSchemasCompatible database.catalog.foreignKeyMapping)
      (fun _ _ _ statement database => statement.ForeignKeySchemaCondition database) :=
  StatementKeeps.ofOwnRun (fun clock counters parameters statement _ holds met =>
    runStatement_parentSchemasCompatibleSelected clock counters parameters statement holds met)
    (fun _ _ _ _ _ _ _ _ _ _ _ _ _ h => h)
    (fun _ _ _ _ _ _ _ _ _ _ holds _ _ member =>
      materialized_satisfies member fun _ copy => copy.parentSchemas holds)

end Belay.Sqlite.Model
