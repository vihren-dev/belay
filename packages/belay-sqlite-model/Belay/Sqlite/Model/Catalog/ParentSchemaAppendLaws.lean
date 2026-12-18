module

public import Belay.Sqlite.Model.Catalog.ParentSchemaLaws
public import Belay.Sqlite.Model.Catalog.ParentKeys
import all Belay.Sqlite.Model.Catalog.ParentKeys
import all Belay.Sqlite.Model.Catalog.DatabaseFacts
public import Belay.Sqlite.Model.Catalog.ParentKeyLookup
import all Belay.Sqlite.Model.Catalog.ParentSchemaLaws
import all Belay.Sqlite.Model.Catalog.DatabaseFactsLaws
import all Belay.Sqlite.Model.Catalog.Database
import all Belay.Sqlite.Model.Catalog.Catalog

public section

set_option doc.verso true

namespace Belay.Sqlite.Model

/-- Any table found after appending one catalog object is an old table at the same position,
or is exactly the appended table at the old catalog length. An index or trigger adds no table.
Proof sketch: split the position below the old length or into the singleton suffix. -/
theorem Catalog.tableAt_append_cases {catalog : Catalog} {object : CatalogObject} {position : Nat} {shape : CatalogTable}
    (found : (catalog ++ [object]).tableAt position = some shape) :
    catalog.tableAt position = some shape ∨ position = catalog.length ∧ object.entry = .table shape := by
  by_cases below : position < catalog.length
  · left
    simpa only [Catalog.tableAt, List.getElem?_append_left below] using found
  · right
    unfold Catalog.tableAt at found
    rw [List.getElem?_append_right (Nat.le_of_not_lt below)] at found
    cases rest : position - catalog.length with
    | zero =>
      refine ⟨by omega, ?_⟩
      rw [rest] at found
      cases object with
      | mk name entry =>
        cases entry <;> simp_all
    | succ n => simp [rest] at found

/-- For any database with compatible schemas, appending an object preserves compatibility
under a new mapping when it agrees on old declarations, old parent selection is unchanged,
and each newly declared key has a located mapping equal to the extended catalog's selection.
The last premise is empty for indexes, triggers and tables without foreign keys. Stored rows
are unrestricted. Proof sketch: reuse each old declaration's schema fact; a newly appended
table uses the explicit facts about its new keys. -/
theorem Database.ParentSchemasCompatible.appendEmpty {database : Database} {mapping nextMapping : ForeignKeyMapping}
    (holds : database.ParentSchemasCompatible mapping) (object : CatalogObject)
    (same : ∀ position table, database.table position = some table → ∀ key ∈ table.shape.allForeignKeys,
      nextMapping.parent position key = mapping.parent position key)
    (selection : ∀ position table, database.table position = some table → ∀ key ∈ table.shape.allForeignKeys,
      (database.catalog ++ [object]).parentLink key = database.catalog.parentLink key)
    (newKeys : ∀ shape, object.entry = .table shape → ∀ key ∈ shape.allForeignKeys,
      (nextMapping.parent database.catalog.length key).isLocated = true ∧
      nextMapping.parent database.catalog.length key = (database.catalog ++ [object]).parentLink key) :
    ({catalog := database.catalog ++ [object], rows := database.rows ++ [[]]} : Database).ParentSchemasCompatible nextMapping := by
  intro position table found key declared
  obtain ⟨shape, atShape, equal⟩ := Option.map_eq_some_iff.mp found
  subst table
  rcases Catalog.tableAt_append_cases atShape with old | ⟨rfl, fresh⟩
  · have oldTable : database.table position = some {shape, rows := database.rows.getD position []} := by
      simp only [Database.table, old, Option.map_some]
    rw [same position _ oldTable key declared, selection position _ oldTable key declared]
    exact holds position _ oldTable key declared
  · exact newKeys shape fresh key declared

end Belay.Sqlite.Model
