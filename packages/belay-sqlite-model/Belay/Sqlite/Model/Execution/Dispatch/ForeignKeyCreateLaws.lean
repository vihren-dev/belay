module

public import Belay.Sqlite.Model.Catalog.ParentSchemaLaws
public import Belay.Sqlite.Model.Execution.Claims.QueryEffectLaws
public import Belay.Sqlite.Model.Execution.Dispatch.StepSemantics
public import Belay.Sqlite.Model.Query.Calm.ReferenceLaws
import Belay.Sqlite.Model.Catalog.CatalogLookupLaws
import Belay.Sqlite.Model.Catalog.DropShapeLaws
import Belay.Sqlite.Model.Catalog.ParentMapLaws
import Belay.Sqlite.Model.Catalog.TableMutationLaws
import Belay.Sqlite.Model.Mutation.ForeignKeys.FrameLaws
import all Belay.Sqlite.Model.Execution.Claims.QueryEffectLaws
import all Belay.Sqlite.Model.Execution.Dispatch.StepSemantics
import all Belay.Sqlite.Model.Execution.State.SqlState

public section

set_option doc.verso true

/-! Foreign-key atoms through the four CREATE forms (table, view, index and trigger), with
separate row-mapping and parent-selection premises. The common frame follows actual statement
execution. -/

namespace Belay.Sqlite.Model

/-- The statement is CREATE TABLE, CREATE VIEW, CREATE INDEX or CREATE TRIGGER for exactly this
object. Its target position is unrestricted here; execution checks that it is the catalog end.
Every other statement fails this condition. Use this relation to share the append frame. -/
def Resolved.Statement.CreatesObject (statement : Resolved.Statement) (object : CatalogObject) : Prop :=
  match statement with
  | .createTable _ name shape => object = {name, entry := .table shape}
  | .createIndex _ name index => object = {name, entry := .index index}
  | .createTrigger _ name trigger => object = {name, entry := .trigger trigger}
  | .createView _ name view => object = {name, entry := .view view}
  | .addColumn .. | .rewrite _ | .dropColumn .. | .drop .. | .insert .. | .upsert .. | .insertSelect .. | .update .. | .delete ..
  | .query .. | .begin | .commit | .rollback | .prepareError .. | .setting .. => False

/-- For every CREATE statement with the specified object, clock, counters, parameters and
input, every success has aligned input storage and appends exactly the object and empty rows.
CREATE has no partial FAIL carrier; other errors require nothing. Proof sketch: inspect the
four CREATE branches and their existing end-position, storage and unique-index checks. -/
theorem runStatement_create_frame (clock : Int) (counters : Counters) (parameters : List Value)
    (statement : Resolved.Statement) (database : Database) (object : CatalogObject)
    (creates : statement.CreatesObject object) :
    (runStatement clock counters parameters statement database).effect.Satisfies
      (fun after => database.rows.length = database.catalog.length ∧
        after = {catalog := database.catalog ++ [object], rows := database.rows ++ [[]]}) := by
  cases statement with
  | createTable target name shape | createView target name shape | createTrigger target name shape =>
    change object = _ at creates
    subst object
    simp only [runStatement, step, Catalog.createTable_eq, Catalog.createView_eq, Catalog.createTrigger_eq]
    split
    · rename_i fits
      simp only [Bool.and_eq_true, beq_iff_eq] at fits
      exact Effect.satisfies_of_effectDatabase ⟨fits.2, rfl⟩
    · intro after kept
      rcases kept with kept | kept <;> cases kept
  | createIndex target name index =>
    change object = _ at creates
    subst object
    simp only [runStatement, step, Catalog.createIndex_eq]
    split
    · rename_i fits
      simp only [Bool.and_eq_true, beq_iff_eq] at fits
      split
      · intro after kept; rcases kept with kept | kept <;> cases kept
      · split
        · intro after kept; rcases kept with kept | kept <;> cases kept
        · exact Effect.satisfies_of_effectDatabase ⟨fits.2, rfl⟩
    · intro after kept; rcases kept with kept | kept <;> cases kept
  | addColumn | rewrite | dropColumn | drop | insert | upsert | insertSelect | update | delete | query | begin | commit
  | rollback | prepareError | setting => exact False.elim creates

/-- For any mapping selected as a function of the catalog, a CREATE statement preserves
row references if the input has them and the extended mapping agrees on every old declaration.
New declarations have no rows, and no parent-key compatibility is assumed. Other error carriers
require nothing. Proof sketch: the CREATE frame exposes an aligned empty append, to which the
independent row-comparison frame applies. -/
theorem runStatement_create_rowReferences (mapping : Catalog → ForeignKeyMapping)
    (clock : Int) (counters : Counters) (parameters : List Value) (statement : Resolved.Statement)
    {database : Database} (object : CatalogObject) (creates : statement.CreatesObject object)
    (holds : database.RowReferencesHold (mapping database.catalog))
    (same : ∀ position table, database.table position = some table → ∀ key ∈ table.shape.allForeignKeys,
      (mapping (database.catalog ++ [object])).parent position key = (mapping database.catalog).parent position key) :
    (runStatement clock counters parameters statement database).effect.Satisfies
      (fun after => after.RowReferencesHold (mapping after.catalog)) := by
  intro after kept
  obtain ⟨aligned, rfl⟩ := runStatement_create_frame clock counters parameters statement database object creates after kept
  exact holds.appendEmpty aligned object same

/-- For any catalog-dependent mapping, a CREATE statement preserves parent-schema
compatibility if the input has it, old declared mappings and selections are unchanged,
and every new declared key maps to a located parent selected by the extended catalog.
The new-key premise is empty for indexes, triggers and tables without keys. Other error
carriers require nothing. Proof sketch: use the CREATE frame and the schema append law. -/
theorem runStatement_create_parentSchemasCompatible (mapping : Catalog → ForeignKeyMapping)
    (clock : Int) (counters : Counters) (parameters : List Value) (statement : Resolved.Statement)
    {database : Database} (object : CatalogObject) (creates : statement.CreatesObject object)
    (holds : database.ParentSchemasCompatible (mapping database.catalog))
    (same : ∀ position table, database.table position = some table → ∀ key ∈ table.shape.allForeignKeys,
      (mapping (database.catalog ++ [object])).parent position key = (mapping database.catalog).parent position key)
    (selection : ∀ position table, database.table position = some table → ∀ key ∈ table.shape.allForeignKeys,
      (database.catalog ++ [object]).parentLink key = database.catalog.parentLink key)
    (newKeys : ∀ shape, object.entry = .table shape → ∀ key ∈ shape.allForeignKeys,
      ((mapping (database.catalog ++ [object])).parent database.catalog.length key).isLocated = true ∧
      (mapping (database.catalog ++ [object])).parent database.catalog.length key =
        (database.catalog ++ [object]).parentLink key) :
    (runStatement clock counters parameters statement database).effect.Satisfies
      (fun after => after.ParentSchemasCompatible (mapping after.catalog)) := by
  intro after kept
  obtain ⟨_, rfl⟩ := runStatement_create_frame clock counters parameters statement database object creates after kept
  exact holds.appendEmpty object same selection newKeys

/-- For any CREATE statement, both FK atoms under the catalog-selected mapping survive
when both hold initially and every new declared key has a located parent in the extended
catalog. Indexes, triggers and tables without foreign keys have no new-key obligation.
Other error carriers impose nothing. Proof sketch: input schema compatibility proves
old selection stability, then apply the separate row and schema CREATE laws. -/
theorem runStatement_create_foreignKeyAtoms (clock : Int) (counters : Counters) (parameters : List Value)
    (statement : Resolved.Statement) {database : Database} (object : CatalogObject)
    (creates : statement.CreatesObject object)
    (holds : database.ParentSchemasCompatible database.catalog.foreignKeyMapping ∧
      database.RowReferencesHold database.catalog.foreignKeyMapping)
    (newKeys : ∀ shape, object.entry = .table shape → ∀ key ∈ shape.allForeignKeys,
      ((database.catalog ++ [object]).parentLink key).isLocated = true) :
    (runStatement clock counters parameters statement database).effect.Satisfies
      (fun after => after.ParentSchemasCompatible after.catalog.foreignKeyMapping ∧
        after.RowReferencesHold after.catalog.foreignKeyMapping) := by
  have selection := holds.1.selection_append [object]
  intro after kept
  constructor
  · exact runStatement_create_parentSchemasCompatible Catalog.foreignKeyMapping clock counters parameters statement object creates
      holds.1 (by simpa only [Catalog.foreignKeyMapping_parent] using selection) selection
      (fun shape entry key declared => by
        rw [Catalog.foreignKeyMapping_parent]
        exact ⟨newKeys shape entry key declared, rfl⟩) after kept
  · exact runStatement_create_rowReferences Catalog.foreignKeyMapping clock counters parameters statement object creates
      holds.2 (by simpa only [Catalog.foreignKeyMapping_parent] using selection) after kept

/-! Plain DROP preserves supplied row comparisons and schema compatibility under separate
transport conditions. The implicit DELETE used by enforced DROP needs its row-engine law too. -/

/-- For any catalog-dependent supplied mapping, plain DROP preserves row references if
they hold initially, each surviving declaration's mapping transports, and every located
parent of a surviving child is kept. Removed children and supporting indexes impose no
condition. This is the path without an implicit row-engine DELETE. Proof sketch: the actual
statement succeeds with exactly the dropped database, so apply the independent row frame. -/
theorem runStatement_drop_rowReferences (mapping : Catalog → ForeignKeyMapping)
    (clock : Int) (counters : Counters) (parameters : List Value) {database : Database}
    (positions : List Nat) (holds : database.RowReferencesHold (mapping database.catalog))
    (moved : ∀ child table, database.table child = some table → !positions.contains child →
      ∀ key ∈ table.shape.allForeignKeys,
        (mapping (database.catalog.drop positions)).parent (keptBelow positions child) key =
          ((mapping database.catalog).parent child key).transport (keptBelow positions))
    (parents : ∀ child table, database.table child = some table → !positions.contains child →
      ∀ key ∈ table.shape.allForeignKeys, ∀ parent comparison,
        (mapping database.catalog).parent child key = .located parent comparison → !positions.contains parent) :
    (runStatement clock counters parameters (.drop positions none) database).effect.Satisfies
      (fun after => after.RowReferencesHold (mapping after.catalog)) := by
  apply Effect.satisfies_of_effectDatabase
  simp only [runStatement, step, Option.map_none, StatementRun.withKeys, effectDatabase, Database.drop_catalog]
  exact (holds.drop positions _ moved parents)

/-- For any catalog-dependent mapping, plain DROP preserves schema compatibility when
it holds initially and each surviving declaration's mapping and selected link transport.
Removed children impose nothing; removing a supporting index can fail the selection premise.
Rows are unrestricted. Proof sketch: actual execution is the catalog drop, then the schema
transport law applies. -/
theorem runStatement_drop_parentSchemasCompatible (mapping : Catalog → ForeignKeyMapping)
    (clock : Int) (counters : Counters) (parameters : List Value) {database : Database}
    (positions : List Nat) (holds : database.ParentSchemasCompatible (mapping database.catalog))
    (moved : ∀ child table, database.table child = some table → !positions.contains child →
      ∀ key ∈ table.shape.allForeignKeys,
        (mapping (database.catalog.drop positions)).parent (keptBelow positions child) key =
          ((mapping database.catalog).parent child key).transport (keptBelow positions))
    (selection : ∀ child table, database.table child = some table → !positions.contains child →
      ∀ key ∈ table.shape.allForeignKeys,
        (database.catalog.drop positions).parentLink key =
          (database.catalog.parentLink key).transport (keptBelow positions)) :
    (runStatement clock counters parameters (.drop positions none) database).effect.Satisfies
      (fun after => after.ParentSchemasCompatible (mapping after.catalog)) := by
  apply Effect.satisfies_of_effectDatabase
  simp only [runStatement, step, Option.map_none, StatementRun.withKeys, effectDatabase, Database.drop_catalog]
  exact (holds.drop positions _ moved selection)

/-- For any plain DROP, both selected FK atoms survive if both hold initially, every
surviving declaration's selected parent is kept, and its selected link transports through
the catalog edit. Removed children impose no condition. Equal ordered eligible indexes and
retained named parents are sufficient for selection transport, as proved by
{name}`Database.ParentSchemasCompatible.selection_drop`. Proof sketch: selected mapping
transport is exactly selection transport, so combine the separate atom laws. -/
theorem runStatement_drop_foreignKeyAtoms (clock : Int) (counters : Counters) (parameters : List Value)
    {database : Database} (positions : List Nat)
    (holds : database.ParentSchemasCompatible database.catalog.foreignKeyMapping ∧
      database.RowReferencesHold database.catalog.foreignKeyMapping)
    (selection : ∀ child table, database.table child = some table → !positions.contains child →
      ∀ key ∈ table.shape.allForeignKeys,
        (database.catalog.drop positions).parentLink key =
          (database.catalog.parentLink key).transport (keptBelow positions))
    (parents : ∀ child table, database.table child = some table → !positions.contains child →
      ∀ key ∈ table.shape.allForeignKeys, ∀ parent comparison,
        database.catalog.parentLink key = .located parent comparison → !positions.contains parent) :
    (runStatement clock counters parameters (.drop positions none) database).effect.Satisfies
      (fun after => after.ParentSchemasCompatible after.catalog.foreignKeyMapping ∧
        after.RowReferencesHold after.catalog.foreignKeyMapping) := by
  intro after kept
  exact ⟨runStatement_drop_parentSchemasCompatible Catalog.foreignKeyMapping clock counters parameters
    positions holds.1 (by simpa only [Catalog.foreignKeyMapping_parent] using selection) selection after kept,
    runStatement_drop_rowReferences Catalog.foreignKeyMapping clock counters parameters
      positions holds.2 (by simpa only [Catalog.foreignKeyMapping_parent] using selection)
      (by simpa only [Catalog.foreignKeyMapping_parent] using parents) after kept⟩

end Belay.Sqlite.Model
