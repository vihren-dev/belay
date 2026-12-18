module

public import Belay.Sqlite.Model.Catalog.ParentSchemaLaws
public import Belay.Sqlite.Model.Execution.Claims.EffectSatisfiesLaws
public import Belay.Sqlite.Model.Execution.Claims.ForeignKeyStatementConditions
public import Belay.Sqlite.Model.Execution.Dispatch.StatementStep
public import Belay.Sqlite.Model.Query.Calm.RowReferenceLaws
import all Belay.Sqlite.Model.Execution.Claims.EffectSatisfiesLaws
import all Belay.Sqlite.Model.Execution.Claims.ForeignKeyAddColumnLaws
import all Belay.Sqlite.Model.Execution.Claims.ForeignKeyStatement
import all Belay.Sqlite.Model.Execution.Claims.ForeignKeyStatementConditions
import all Belay.Sqlite.Model.Execution.Claims.ForeignKeyStatementLaws
import all Belay.Sqlite.Model.Execution.Dispatch.ForeignKeyCreateLaws
import all Belay.Sqlite.Model.Execution.Dispatch.ForeignKeyDdlDropLaws
import all Belay.Sqlite.Model.Execution.Dispatch.ForeignKeyDropCatalogLaws
import all Belay.Sqlite.Model.Execution.Dispatch.ForeignKeySelectedStatementLaws
import all Belay.Sqlite.Model.Execution.Dispatch.ResolvedStatementDropColumnLaws
import all Belay.Sqlite.Model.Execution.Dispatch.ResolvedStatementRewriteLaws
import all Belay.Sqlite.Model.Execution.Dispatch.StatementStep
import all Belay.Sqlite.Model.Execution.State.Outcome
import all Belay.Sqlite.Model.Execution.State.StatementRun

public section

set_option doc.verso true

/-! Parent-schema compatibility and both atoms together, through every resolved statement, for the
mapping that the catalog selects. A schema statement changes the catalog, so a fixed mapping cannot
describe the database after it; the selected mapping can. -/

namespace Belay.Sqlite.Model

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
    exact runStatement_rewrite_satisfies clock counters parameters renamed holds fun same =>
      ⟨holds.1.of_outline same condition, holds.2.of_outline same condition⟩
  | begin | commit | rollback | insert | update | upsert | insertSelect | delete | prepareError | query | setting =>
    exact written condition trivial

end Belay.Sqlite.Model
