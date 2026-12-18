module

public import Belay.Sqlite.Model.Catalog.CatalogDrop
import all Belay.Sqlite.Model.Catalog.AddColumnReadLaws
import all Belay.Sqlite.Model.Catalog.DatabaseFacts
public import Belay.Sqlite.Model.Catalog.ParentSchemaLaws
public import Belay.Sqlite.Model.Catalog.Catalog
public import Belay.Sqlite.Model.Catalog.ParentKeyLookup
public import Belay.Sqlite.Model.Catalog.AddColumnReadLaws
import Belay.Sqlite.Model.Catalog.AppendNonmatchLaws
import Belay.Sqlite.Model.Catalog.ParentSelectionLaws
import Belay.Sqlite.Model.Catalog.AddColumnSelectionLaws
import all Belay.Sqlite.Model.Catalog.ParentSchemaLaws
import all Belay.Sqlite.Model.Catalog.Database
import all Belay.Sqlite.Model.Catalog.CatalogObjects
import all Belay.Sqlite.Model.Catalog.Catalog
import all Belay.Sqlite.Model.Catalog.ParentKeyLookup
import all Belay.Sqlite.Model.Catalog.ForeignKeyMapping

public section

set_option doc.verso true

/-! Selection of foreign key parents after CREATE, DROP and ADD COLUMN. -/

namespace Belay.Sqlite.Model

/-- For every catalog and object: every declaration of every table of the catalog selects the same
parent link in the catalog with the object appended. The statement CREATE appends the object. An
index or a table can change the selected parent of an old declaration. A view can too: it takes the
name of a parent that did not exist, and the link changes from missing to mismatch
({name}`Catalog.parentLink`). A trigger cannot. -/
def Catalog.CreateKeepsSelection (catalog : Catalog) (object : CatalogObject) : Prop :=
  ∀ position shape, catalog.tableAt position = some shape → ∀ key ∈ shape.allForeignKeys,
    (catalog ++ [object]).parentLink key = catalog.parentLink key

/-- For every catalog and object: if the object is a table, every declaration of the table has
a located parent in the catalog with the object appended. Another object requires nothing. A
forward reference to a table that does not exist yet does not meet it. -/
def Catalog.CreateLocatesNewKeys (catalog : Catalog) (object : CatalogObject) : Prop :=
  ∀ shape, object.entry = .table shape → ∀ key ∈ shape.allForeignKeys,
    ((catalog ++ [object]).parentLink key).isLocated = true

/-- For every catalog and positions to drop: every declaration of every kept table selects, after
the drop, the parent link that it selected before, moved to the kept positions. A removed index
that supported a parent key, or a removed parent, does not meet it. -/
def Catalog.DropKeepsSelection (catalog : Catalog) (positions : List Nat) : Prop :=
  ∀ child shape, catalog.tableAt child = some shape → !positions.contains child →
    ∀ key ∈ shape.allForeignKeys,
      (catalog.drop positions).parentLink key = (catalog.parentLink key).transport (keptBelow positions)

/-- For every catalog and positions to drop: every located parent of every declaration of every kept
table is kept. -/
def Catalog.DropKeepsParents (catalog : Catalog) (positions : List Nat) : Prop :=
  ∀ child shape, catalog.tableAt child = some shape → !positions.contains child →
    ∀ key ∈ shape.allForeignKeys, ∀ parent comparison,
      catalog.parentLink key = .located parent comparison → !positions.contains parent

/-- For every catalog, target and column: every declaration of every table of the catalog selects
the same parent link in the catalog with the column added to the target. -/
def Catalog.AddColumnKeepsSelection (catalog : Catalog) (target : Nat) (column : CatalogColumn) : Prop :=
  ∀ position shape, catalog.tableAt position = some shape → ∀ key ∈ shape.allForeignKeys,
    (catalog.addColumn target column).parentLink key = catalog.parentLink key

/-- For every catalog, target and column: every declaration of the column has a located parent in
the catalog with the column added. A column without {lit}`REFERENCES` meets it. -/
def Catalog.AddColumnLocatesNewKeys (catalog : Catalog) (target : Nat) (column : CatalogColumn) : Prop :=
  ∀ key ∈ column.foreignKeys, ((catalog.addColumn target column).parentLink key).isLocated = true

/-- For every database and mapping: if the parent schemas of the database are compatible with the
mapping, they are compatible with the mapping that the catalog selects. Proof sketch: compatibility
makes the mapping equal to the selected parent link, which the selected mapping also reads. -/
theorem Database.ParentSchemasCompatible.selected {database : Database} {mapping : ForeignKeyMapping}
    (holds : database.ParentSchemasCompatible mapping) :
    database.ParentSchemasCompatible database.catalog.foreignKeyMapping := by
  intro position table present key declared
  obtain ⟨located, same⟩ := holds position table present key declared
  refine ⟨?_, rfl⟩
  change (database.catalog.parentLink key).isLocated = true
  rw [← same]
  exact located

/-- For every database with compatible parent schemas under a supplied mapping, and every object:
the catalog keeps the selected parent of every old declaration when CREATE appends the object
({name}`Catalog.CreateKeepsSelection`). So a statement for both atoms needs no premise for the
selection of old declarations. Proof sketch: {name}`Database.ParentSchemasCompatible.selection_append`
for the table at each position. -/
theorem Database.ParentSchemasCompatible.createKeepsSelection {database : Database} {mapping : ForeignKeyMapping}
    (holds : database.ParentSchemasCompatible mapping) (object : CatalogObject) :
    database.catalog.CreateKeepsSelection object :=
  fun position shape found key declared =>
    holds.selection_append [object] position { shape, rows := database.rows.getD position [] }
      (by simp only [Database.table, found, Option.map_some]) key declared

/-- Old foreign keys keep their parents when the lookup reads only the original columns.
Proof sketch: Apply the parent lookup law for adding a column to each selected key. -/
theorem Catalog.AddColumnKeepsSelection.of_below {database : Database} {target : Nat}
    (column : CatalogColumn) (below : database.SelectionBelowAt target) :
    database.catalog.AddColumnKeepsSelection target column :=
  fun _ _ _ key _ => Catalog.parentLink_addColumn database.catalog target column key below

/-- For every catalog, view and foreign key whose referenced table name is not the name of the view:
the catalog with the view appended gives the key the parent link that the catalog gives. Proof
sketch: the name lookup skips the appended view ({name}`findPosition_append_single_rejected`), and a view
adds no index to the parent keys. -/
theorem Catalog.parentLink_createView_of_other_name (catalog : Catalog) (name : Identifier) (view : CatalogView)
    (key : ForeignKey) (other : name.sameName key.table = false) :
    (catalog.createView name view).parentLink key = catalog.parentLink key := by
  have lookup : (catalog.createView name view).find key.table = catalog.find key.table := by
    unfold Catalog.find Catalog.createView
    exact findPosition_append_single_rejected catalog (by simp [other])
  have tables : (catalog.createView name view).findTable key.table = catalog.findTable key.table := by
    unfold Catalog.findTable
    rw [lookup]
  have views : (catalog.createView name view).findView key.table = catalog.findView key.table := by
    unfold Catalog.findView
    rw [lookup]
  have indexes (position : Nat) (shape : CatalogTable) :
      (catalog.createView name view).parentKey position shape key = catalog.parentKey position shape key := by
    simp [Catalog.parentKey, Catalog.parentIndexes, Catalog.createView, List.filterMap_append]
  unfold Catalog.parentLink
  rw [tables, views]
  cases catalog.findTable key.table with
  | none => rfl
  | some pair => simp only [indexes]

/-- For every catalog and view: CREATE VIEW keeps the selected parent of every old declaration
when no declaration of a table names the view. Proof sketch: apply
{name}`Catalog.parentLink_createView_of_other_name` to each declaration. -/
theorem Catalog.createKeepsSelection_view (catalog : Catalog) (name : Identifier) (view : CatalogView)
    (unnamed : ∀ position shape, catalog.tableAt position = some shape → ∀ key ∈ shape.allForeignKeys,
      name.sameName key.table = false) :
    catalog.CreateKeepsSelection {name, entry := .view view} := fun position shape found key declared =>
  Catalog.parentLink_createView_of_other_name catalog name view key (unnamed position shape found key declared)

/-- CREATE preserves the selected parent of each existing declaration.
Proof sketch: unfold the selection condition. -/
theorem Catalog.CreateKeepsSelection_iff (catalog : Catalog) (object : CatalogObject) :
    catalog.CreateKeepsSelection object ↔
  ∀ position shape, catalog.tableAt position = some shape → ∀ key ∈ shape.allForeignKeys,
    (catalog ++ [object]).parentLink key = catalog.parentLink key := Iff.rfl

/-- CREATE locates every parent declared by the new table.
Proof sketch: unfold the selection condition. -/
theorem Catalog.CreateLocatesNewKeys_iff (catalog : Catalog) (object : CatalogObject) :
    catalog.CreateLocatesNewKeys object ↔
  ∀ shape, object.entry = .table shape → ∀ key ∈ shape.allForeignKeys,
    ((catalog ++ [object]).parentLink key).isLocated = true := Iff.rfl

/-- DROP transports the selected parent of each surviving declaration.
Proof sketch: unfold the selection condition. -/
theorem Catalog.DropKeepsSelection_iff (catalog : Catalog) (positions : List Nat) :
    catalog.DropKeepsSelection positions ↔
  ∀ child shape, catalog.tableAt child = some shape → !positions.contains child →
    ∀ key ∈ shape.allForeignKeys,
      (catalog.drop positions).parentLink key = (catalog.parentLink key).transport (keptBelow positions) := Iff.rfl

/-- DROP retains each located parent of a surviving declaration.
Proof sketch: unfold the selection condition. -/
theorem Catalog.DropKeepsParents_iff (catalog : Catalog) (positions : List Nat) :
    catalog.DropKeepsParents positions ↔
  ∀ child shape, catalog.tableAt child = some shape → !positions.contains child →
    ∀ key ∈ shape.allForeignKeys, ∀ parent comparison,
      catalog.parentLink key = .located parent comparison → !positions.contains parent := Iff.rfl

/-- Adding a column preserves each existing parent selection.
Proof sketch: unfold the selection condition. -/
theorem Catalog.AddColumnKeepsSelection_iff (catalog : Catalog) (target : Nat) (column : CatalogColumn) :
    catalog.AddColumnKeepsSelection target column ↔
  ∀ position shape, catalog.tableAt position = some shape → ∀ key ∈ shape.allForeignKeys,
    (catalog.addColumn target column).parentLink key = catalog.parentLink key := Iff.rfl

/-- Adding a column locates the parent of each new declaration.
Proof sketch: unfold the selection condition. -/
theorem Catalog.AddColumnLocatesNewKeys_iff (catalog : Catalog) (target : Nat) (column : CatalogColumn) :
    catalog.AddColumnLocatesNewKeys target column ↔
  ∀ key ∈ column.foreignKeys, ((catalog.addColumn target column).parentLink key).isLocated = true := Iff.rfl

end Belay.Sqlite.Model
