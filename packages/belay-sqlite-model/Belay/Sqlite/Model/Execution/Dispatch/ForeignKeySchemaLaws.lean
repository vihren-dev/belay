module

public import Belay.Sqlite.Model.Catalog.ParentSchemaLaws
public import Belay.Sqlite.Model.Execution.Claims.QueryEffectLaws
public import Belay.Sqlite.Model.Execution.Claims.RunHoldsLaws
public import Belay.Sqlite.Model.Execution.Dispatch.StepSemantics
public import Belay.Sqlite.Model.Execution.Dispatch.WriteExecution
import all Belay.Sqlite.Model.Execution.Claims.ForeignKeyRunLaws
import all Belay.Sqlite.Model.Execution.Claims.QueryEffectLaws
import all Belay.Sqlite.Model.Execution.Claims.RunHoldsLaws
import all Belay.Sqlite.Model.Execution.Dispatch.AdmittedRowsOnlyLaws
import all Belay.Sqlite.Model.Execution.Dispatch.AdmittedWriteReadinessLaws
import all Belay.Sqlite.Model.Execution.Dispatch.InsertSelectOutcomeLaws
import all Belay.Sqlite.Model.Execution.Dispatch.KeysUniqueWriteLaws
import all Belay.Sqlite.Model.Execution.Dispatch.RowLocalInvariantLaws
import all Belay.Sqlite.Model.Execution.Dispatch.StepSemantics
import all Belay.Sqlite.Model.Execution.Dispatch.WriteExecution
import all Belay.Sqlite.Model.Execution.Frame.StatementKeepsLaws
import all Belay.Sqlite.Model.Execution.State.SqlState

public section

set_option doc.verso true

namespace Belay.Sqlite.Model

/-- For every supplied mapping, row work, rules and input database with compatible parent
schemas, the row engine retains that schema fact on success and partial FAIL. Other errors
require nothing of their carrier. Triggers, actions, recursion depth, enforcement and stored
rows are unrestricted. Proof sketch: use the existing row-engine preservation theorem with
{name}`parentSchemasCompatibleLaws`; all its writes retain the catalog. -/
theorem rowsKeys_parentSchemasCompatible (mapping : ForeignKeyMapping) (rules : Resolved.WriteRules)
    (clock : Int) (target : Nat) (work : RowWork) {database : Database}
    (holds : database.ParentSchemasCompatible mapping) (plain : Bool) (algorithm : Option ConflictAlgorithm) :
    (rowsKeys rules clock target work database plain algorithm).effect.Satisfies
      (Database.ParentSchemasCompatible mapping) :=
  rowsKeys_satisfies (parentSchemasCompatibleLaws mapping) rules clock target work holds plain algorithm

/-- The statement is INSERT, UPDATE, UPSERT, DELETE, a query, a setting, a preparation error
or transaction control. These forms retain the catalog, including while their triggers and
actions write rows. CREATE, ADD COLUMN, RENAME and DROP require their own schema conditions and do
not meet this sufficient condition. -/
-- The exported decision procedure reduces this predicate by statement constructor.
@[expose] def Resolved.Statement.KeepsParentSchema : Resolved.Statement → Prop
  | .begin | .commit | .rollback | .insert .. | .update .. | .upsert .. | .insertSelect .. | .delete ..
  | .prepareError _ | .query .. | .setting _ _ => True
  | .createTableAs .. | .createTable .. | .createView .. | .createIndex .. | .createTrigger .. | .addColumn .. | .rewrite _ | .dropColumn .. | .drop .. => False

/-- Whether a statement meets the catalog-preserving condition is decidable from its form. -/
instance (statement : Resolved.Statement) : Decidable statement.KeepsParentSchema := by
  cases statement <;> simp only [Resolved.Statement.KeepsParentSchema] <;> infer_instance

/-! Parent-schema compatibility through statements that retain the catalog. Foreign-key
enforcement and stored rows are unrestricted: this atom reads declarations and parent selection. -/

/-- For every mapping, clock, counters, parameters and input with compatible parent schemas,
a statement satisfying {name}`Resolved.Statement.KeepsParentSchema` preserves compatibility
on success and partial FAIL. Other error carriers impose no condition; SQL retains the input
or restores its snapshot. Proof sketch: plain writes retain the catalog, row-engine writes
use {name}`rowsKeys_parentSchemasCompatible`, and the remaining forms keep the database. -/
theorem runStatement_parentSchemasCompatible (mapping : ForeignKeyMapping) (clock : Int)
    (counters : Counters) (parameters : List Value) (statement : Resolved.Statement) {database : Database}
    (holds : database.ParentSchemasCompatible mapping) (met : statement.KeepsParentSchema) :
    (runStatement clock counters parameters statement database).effect.Satisfies
      (Database.ParentSchemasCompatible mapping) := by
  cases statement with
  | createTableAs | createTable | createView | createIndex | createTrigger | addColumn | rewrite | dropColumn | drop => exact False.elim met
  | begin | commit | rollback | prepareError | query | setting =>
    apply Effect.satisfies_of_database holds
    apply runStatement_keeps_database
    simp
  | insert target rows returning subqueries rules =>
    cases rules with
    | none =>
      exact Effect.satisfies_of_effectDatabase (holds.catalog_eq
        ((runStatement_plain_rowsOnly clock counters parameters _ database target (.inl ⟨rows, returning, subqueries, rfl⟩)).catalog))
    | some rules =>
      simp only [runStatement, Option.map_some, StatementRun.withKeys]
      split
      · exact Effect.satisfies_of_database holds rfl
      · exact rowsKeys_parentSchemasCompatible mapping rules clock target _ holds _ _
  | update target assignments filter returning subqueries rules =>
    cases rules with
    | none =>
      exact Effect.satisfies_of_effectDatabase (holds.catalog_eq
        ((runStatement_plain_rowsOnly clock counters parameters _ database target
          (.inr (.inl ⟨assignments, filter, returning, subqueries, rfl⟩))).catalog))
    | some rules =>
      simp only [runStatement, Option.map_some, StatementRun.withKeys]
      split
      · exact Effect.satisfies_of_database holds rfl
      · exact rowsKeys_parentSchemasCompatible mapping rules _ target _ holds _ _
  | upsert target rows clauses returning algorithm subqueries rules =>
    cases rules with
    | none =>
      exact Effect.satisfies_of_effectDatabase (holds.catalog_eq
        ((runStatement_plain_rowsOnly clock counters parameters _ database target
          (.inr (.inr (.inl ⟨rows, clauses, returning, algorithm, subqueries, rfl⟩)))).catalog))
    | some rules =>
      simp only [runStatement, Option.map_some, StatementRun.withKeys]
      split
      · exact Effect.satisfies_of_database holds rfl
      · exact rowsKeys_parentSchemasCompatible mapping rules clock target _ holds _ _
  | insertSelect target cells query clauses returning algorithm subqueries rules =>
    cases rules with
    | none =>
      exact runStatement_insertSelect_none_satisfies clock counters parameters target cells query clauses returning algorithm subqueries holds
        fun literals => Effect.satisfies_of_effectDatabase (holds.catalog_eq
          ((runStatement_plain_rowsOnly clock counters parameters _ database target
            (.inr (.inr (.inl ⟨literals, clauses, returning, algorithm, subqueries, rfl⟩)))).catalog))
    | some rules =>
      exact runStatement_insertSelect_some_satisfies clock counters parameters target cells query clauses returning algorithm subqueries rules holds
        fun _ _ _ plain conflict => rowsKeys_parentSchemasCompatible mapping rules clock target _ holds plain conflict
  | delete target filter returning subqueries rules =>
    cases rules with
    | none =>
      exact Effect.satisfies_of_effectDatabase (holds.catalog_eq
        ((runStatement_plain_rowsOnly clock counters parameters _ database target
          (.inr (.inr (.inr ⟨filter, returning, subqueries, rfl⟩)))).catalog))
    | some rules =>
      simp only [runStatement, Option.map_some, StatementRun.withKeys]
      split
      · exact Effect.satisfies_of_database holds rfl
      · exact rowsKeys_parentSchemasCompatible mapping rules _ target _ holds _ _

/-! Parent-schema compatibility through the existing SQL and surface runs. An open transaction
requires the fact on its saved snapshot too, because ROLLBACK can restore that database. -/

/-- For every supplied mapping, each statement satisfying
{name}`Resolved.Statement.KeepsParentSchema` preserves compatible parent schemas. The condition
does not inspect stored rows. Proof sketch: specialize the statement theorem. -/
theorem parentSchemasCompatibleKeeps (mapping : ForeignKeyMapping) :
    StatementKeeps (Database.ParentSchemasCompatible mapping)
      (fun _ _ _ statement _ => statement.KeepsParentSchema) :=
  StatementKeeps.ofOwnRun (fun clock counters parameters statement _ holds met =>
    runStatement_parentSchemasCompatible mapping clock counters parameters statement holds met)
    (fun _ _ _ _ _ _ _ _ _ _ _ _ _ h => h)
    (fun _ _ _ _ _ _ _ _ _ _ _ met => False.elim met)

end Belay.Sqlite.Model
