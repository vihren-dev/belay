module

public import Belay.Sqlite.Model.Catalog.AddColumnReadLaws
public import Belay.Sqlite.Model.Execution.Dispatch.ForeignKeyCreateLaws
import all Belay.Sqlite.Model.Execution.Claims.ForeignKeyDdlConditions
import all Belay.Sqlite.Model.Execution.Claims.QueryEffectLaws
import all Belay.Sqlite.Model.Execution.Dispatch.ForeignKeyCreateLaws
import all Belay.Sqlite.Model.Execution.Dispatch.ForeignKeyDropLaws
import all Belay.Sqlite.Model.Execution.Dispatch.StepSemantics
import all Belay.Sqlite.Model.Execution.State.SqlState

public section

set_option doc.verso true

namespace Belay.Sqlite.Model

/-- For every CREATE statement of an object, clock, counters, parameters and database with row
references under the selected mapping: if every old declaration keeps its selected parent
({name}`Catalog.CreateKeepsSelection`), the database after the statement has row references under
its selected mapping. Other error carriers require nothing. Proof sketch: the law for an
arbitrary mapping function, where the mapping function reads the parent link of the catalog. -/
theorem runStatement_create_rowReferencesSelected (clock : Int) (counters : Counters) (parameters : List Value)
    (statement : Resolved.Statement) {database : Database} (object : CatalogObject)
    (creates : statement.CreatesObject object)
    (holds : database.RowReferencesHold database.catalog.foreignKeyMapping)
    (kept : database.catalog.CreateKeepsSelection object) :
    (runStatement clock counters parameters statement database).effect.Satisfies
      (fun after => after.RowReferencesHold after.catalog.foreignKeyMapping) :=
  runStatement_create_rowReferences Catalog.foreignKeyMapping clock counters parameters statement object creates
    holds fun _ table found key declared => by
      simp only [Catalog.foreignKeyMapping_parent]
      exact (Catalog.CreateKeepsSelection_iff _ _).mp kept _ table.shape (Database.tableAt_of_table found) key declared

/-- For every CREATE statement of an object, clock, counters, parameters and database with
compatible parent schemas under the selected mapping: if every old declaration keeps its selected
parent ({name}`Catalog.CreateKeepsSelection`) and every declaration of a new table has a located
parent ({name}`Catalog.CreateLocatesNewKeys`), the database after the statement has compatible parent
schemas under its selected mapping. Other error carriers require nothing. Proof sketch: the law for
an arbitrary mapping function, where the new mapping is the new selection by definition. -/
theorem runStatement_create_parentSchemasCompatibleSelected (clock : Int) (counters : Counters)
    (parameters : List Value) (statement : Resolved.Statement) {database : Database} (object : CatalogObject)
    (creates : statement.CreatesObject object)
    (holds : database.ParentSchemasCompatible database.catalog.foreignKeyMapping)
    (kept : database.catalog.CreateKeepsSelection object) (locates : database.catalog.CreateLocatesNewKeys object) :
    (runStatement clock counters parameters statement database).effect.Satisfies
      (fun after => after.ParentSchemasCompatible after.catalog.foreignKeyMapping) :=
  let selection := fun position (table : Table) (found : database.table position = some table) key declared =>
    (Catalog.CreateKeepsSelection_iff _ _).mp kept position table.shape (Database.tableAt_of_table found) key declared
  runStatement_create_parentSchemasCompatible Catalog.foreignKeyMapping clock counters parameters statement object
    creates holds (by simpa only [Catalog.foreignKeyMapping_parent] using selection) fun shape entry key declared => by
      simp only [Catalog.foreignKeyMapping_parent]
      have found := (Catalog.CreateLocatesNewKeys_iff _ _).mp locates shape entry key declared
      rw [Catalog.parentLink_append_of_isLocated _ found]
      exact ⟨found, rfl⟩

/-- For every plain DROP and database with row references under the selected mapping: if every kept
declaration keeps its selected parent, moved to the kept positions
({name}`Catalog.DropKeepsSelection`), and every located parent of it is kept
({name}`Catalog.DropKeepsParents`), the database after the statement has row references under
its selected mapping. Other error carriers require nothing. Proof sketch: the law for an arbitrary
mapping function, where the mapping reads the parent link. -/
theorem runStatement_drop_rowReferencesSelected (clock : Int) (counters : Counters) (parameters : List Value)
    (positions : List Nat) {database : Database}
    (holds : database.RowReferencesHold database.catalog.foreignKeyMapping)
    (moved : database.catalog.DropKeepsSelection positions) (parents : database.catalog.DropKeepsParents positions) :
    (runStatement clock counters parameters (.drop positions none) database).effect.Satisfies
      (fun after => after.RowReferencesHold after.catalog.foreignKeyMapping) :=
  runStatement_drop_rowReferences Catalog.foreignKeyMapping clock counters parameters positions holds
    (fun child table found kept key declared => by
      simp only [Catalog.foreignKeyMapping_parent]
      exact (Catalog.DropKeepsSelection_iff _ _).mp moved child table.shape (Database.tableAt_of_table found) kept key declared)
    (fun child table found kept key declared => by
      simp only [Catalog.foreignKeyMapping_parent]
      exact (Catalog.DropKeepsParents_iff _ _).mp parents child table.shape (Database.tableAt_of_table found) kept key declared)
    (database.dropWithSequence_references positions)

/-- For every DROP, with or without rules, and database with compatible parent schemas under the
selected mapping: if every kept declaration keeps its selected parent, moved to the kept positions
({name}`Catalog.DropKeepsSelection`), the database after the statement has compatible parent schemas
under its selected mapping. Other error carriers require nothing. Proof sketch: the laws for an
arbitrary mapping function, where the mapping reads the parent link. -/
theorem runStatement_drop_parentSchemasCompatibleSelected (clock : Int) (counters : Counters)
    (parameters : List Value) (positions : List Nat) (rules : Option Resolved.WriteRules) {database : Database}
    (holds : database.ParentSchemasCompatible database.catalog.foreignKeyMapping)
    (moved : database.catalog.DropKeepsSelection positions) :
    (runStatement clock counters parameters (.drop positions rules) database).effect.Satisfies
      (fun after => after.ParentSchemasCompatible after.catalog.foreignKeyMapping) := by
  cases rules with
  | none =>
    exact runStatement_drop_parentSchemasCompatible Catalog.foreignKeyMapping clock counters parameters positions
      holds (fun child table found kept key declared => by
      simp only [Catalog.foreignKeyMapping_parent]
      exact (Catalog.DropKeepsSelection_iff _ _).mp moved child table.shape (Database.tableAt_of_table found) kept key declared)
      fun child table found kept key declared => (Catalog.DropKeepsSelection_iff _ _).mp moved child table.shape (Database.tableAt_of_table found) kept key declared
  | some rules =>
    exact runStatement_drop_enforced_parentSchemasCompatible Catalog.foreignKeyMapping rules clock counters parameters
      positions holds (by simpa only [Catalog.foreignKeyMapping_parent] using (Catalog.DropKeepsSelection_iff _ _).mp moved)
        ((Catalog.DropKeepsSelection_iff _ _).mp moved)

end Belay.Sqlite.Model
