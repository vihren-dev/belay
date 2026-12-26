module

public import Belay.Sqlite.Model.Catalog.AddColumnReadLaws
public import Belay.Sqlite.Model.Catalog.ParentSchemaLaws
public import Belay.Sqlite.Model.Execution.Dispatch.MaterializeLaws
public import Belay.Sqlite.Model.Query.Calm.ReferenceLaws
import Belay.Sqlite.Model.Catalog.DropShapeLaws
import Belay.Sqlite.Model.Catalog.IndexSupportLaws
import Belay.Sqlite.Model.Catalog.ParentChildLaws
import Belay.Sqlite.Model.Catalog.ParentMapLaws
import Belay.Sqlite.Model.Catalog.StoredCellLaws
import Belay.Sqlite.Model.Catalog.TableMutationLaws
import Belay.Sqlite.Model.Mutation.ForeignKeys.FrameLaws
import all Belay.Sqlite.Model.Catalog.CatalogData
import all Belay.Sqlite.Model.Query.Calm.ReferenceLaws

public section

set_option doc.verso true

/-! Foreign keys across CREATE TABLE AS SELECT. -/

namespace Belay.Sqlite.Model.Materialized

variable {database db : Database} {target : Nat} {name : Identifier} {shape : CatalogTable}

/-- No inferred column or table declares a foreign key. -/
private theorem noKeys (copy : Materialized database target name shape db) : shape.allForeignKeys = [] := by
  rw [copy.plain]
  simp [CatalogTable.allForeignKeys]

/-- For any input database, target, name, shape and output database,
{name}`Materialized` implies that {name}`CatalogTable.autoIncrement` is
false for the shape. Proof sketch: the plain shape has the default
table options. -/
private theorem noAuto (copy : Materialized database target name shape db) : shape.autoIncrement = false := by
  rw [copy.plain]

/-- The inferred table is the only appended object. -/
private theorem catalog (copy : Materialized database target name shape db) :
    db.catalog = database.catalog ++ [{ name, entry := .table shape }] := by
  simp [copy.frame.1, Catalog.createTableWithSequence_eq, Catalog.needsSequence, copy.noAuto, Catalog.createTable_eq]

/-- For every successful copy, compatibility under the selected mapping survives.
Proof sketch: the old declarations keep their selected parent by compatibility.
The new table has no declarations. Rows do not affect schema compatibility. -/
theorem parentSchemas (copy : Materialized database target name shape db)
    (holds : database.ParentSchemasCompatible database.catalog.foreignKeyMapping) :
    db.ParentSchemasCompatible db.catalog.foreignKeyMapping := by
  rw [copy.catalog]
  refine Database.ParentSchemasCompatible.catalog_eq
    (holds.appendEmpty {name, entry := .table shape} ?_ (holds.selection_append _) ?_) copy.catalog
  · intro position table found key declared
    simp only [Catalog.foreignKeyMapping_parent]
    exact holds.selection_append _ position table found key declared
  · intro table entry key declared
    change CatalogEntry.table shape = .table table at entry
    cases entry
    simp [copy.noKeys] at declared

/-- For every successful copy, the selected row references survive if they held
before and each old declaration keeps its parent selection. Proof sketch: append
the empty table. It declares no keys. Each located parent was already present,
so installing the new rows cannot change any foreign-key comparison. -/
theorem rowReferences (copy : Materialized database target name shape db)
    (holds : database.RowReferencesHold database.catalog.foreignKeyMapping)
    (kept : database.catalog.CreateKeepsSelection { name, entry := .table shape }) :
    db.RowReferencesHold db.catalog.foreignKeyMapping := by
  let object : CatalogObject := { name, entry := .table shape }
  have same : ∀ position table, database.catalog.tableAt position = some table → ∀ key ∈ table.allForeignKeys,
      (database.catalog ++ [object]).parentLink key = database.catalog.parentLink key := by
    intro position table found key declared
    simpa [object, Catalog.createExtra_eq, Catalog.needsSequence, copy.noAuto] using
      (Catalog.CreateKeepsSelection_iff _ _).mp kept position table found key declared
  have emptyRows : (database.createTableWithSequence name shape).RowReferencesHold
      (database.createTableWithSequence name shape).catalog.foreignKeyMapping := by
    simp [Database.createTableWithSequence_eq, Catalog.needsSequence, copy.noAuto, Database.createTable_eq,
      Catalog.createTable_eq]
    refine holds.appendEmpty copy.aligned object ?_
    intro position table found key declared
    simp only [Catalog.foreignKeyMapping_parent]
    exact same position table.shape (Database.tableAt_of_table found) key declared
  obtain ⟨rows, installed, _⟩ := copy.written
  apply emptyRows.rowsOnlyAt (target := target) _ ((Database.rowsOnlyAt_iff _ _ _).mpr
    (.inr ⟨_, rows, copy.empty, installed⟩))
  rw [Database.catalog_createTableWithSequence, ← copy.frame.1, copy.catalog, copy.position]
  intro link member
  obtain ⟨_, parent, table, atTable, declared⟩ :=
    (Catalog.mem_childLinks_iff _ link.child link).mp ((mem_childLinks_iff _ _ _).mpr ⟨member, rfl⟩)
  rcases Catalog.tableAt_append_cases atTable with old | ⟨_, entry⟩
  · have present : database.table link.child = some {shape := table, rows := database.rows.getD link.child []} :=
      by simp only [Database.table_eq, old, Option.map_some]
    refine ⟨Nat.ne_of_lt (Database.table_lt present), ?_⟩
    intro pos key located
    rw [parent, same link.child table old link.key declared] at located
    obtain ⟨_, found, _⟩ := Catalog.parentLink_located located
    exact Nat.ne_of_lt (Database.table_lt (database.table_of_findTable _ _ _ found))
  · change CatalogEntry.table shape = .table table at entry
    cases entry
    simp [copy.noKeys] at declared

end Belay.Sqlite.Model.Materialized
