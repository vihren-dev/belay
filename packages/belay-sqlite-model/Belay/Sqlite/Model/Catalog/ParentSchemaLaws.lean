module

public import Belay.Sqlite.Model.Catalog.CatalogData
public import Belay.Sqlite.Model.Catalog.DatabaseData
import Belay.Sqlite.Model.Catalog.CatalogValidityLaws
import Belay.Sqlite.Model.Catalog.DropKeyLaws
import Belay.Sqlite.Model.Catalog.DropShapeLaws
import Belay.Sqlite.Model.Catalog.StoredCellLaws
import all Belay.Sqlite.Model.Catalog.CatalogData
import all Belay.Sqlite.Model.Catalog.DatabaseData
import all Belay.Sqlite.Model.Catalog.StoredCellLaws

public section

set_option doc.verso true

/-! Compatibility with the catalog's parent choices, including for empty child tables. -/

namespace Belay.Sqlite.Model

/-- For every foreign key declared by the table, the supplied parent is located and equals
the catalog's selection. Empty tables still require compatible parent schemas. A table without
foreign keys requires nothing. -/
def Table.ParentSchemasCompatible (mapping : ForeignKeyMapping) (catalog : Catalog) (position : Nat)
    (table : Table) : Prop :=
  ∀ key ∈ table.shape.allForeignKeys,
    (mapping.parent position key).isLocated = true ∧ mapping.parent position key = catalog.parentLink key

/-- Every declared foreign key in every table satisfies {name}`Table.ParentSchemasCompatible`.
This depends on declarations and selected parent keys, regardless of stored rows. A database
without foreign keys satisfies it. -/
def Database.ParentSchemasCompatible (mapping : ForeignKeyMapping) (database : Database) : Prop :=
  database.EveryTable fun position table => table.ParentSchemasCompatible mapping database.catalog position

/-- Execute {name}`Table.ParentSchemasCompatible`, including declarations without child rows. -/
def Table.parentSchemasCompatible (mapping : ForeignKeyMapping) (catalog : Catalog) (position : Nat)
    (table : Table) : Bool :=
  table.shape.allForeignKeys.all fun key =>
    (mapping.parent position key).isLocated && mapping.parent position key == catalog.parentLink key

/-- For every mapping, catalog, position and table, the schema check returns true exactly when
{name}`Table.ParentSchemasCompatible` holds. Proof sketch: expand the finite check and equality. -/
theorem Table.parentSchemasCompatible_iff (mapping : ForeignKeyMapping) (catalog : Catalog) (position : Nat)
    (table : Table) : table.parentSchemasCompatible mapping catalog position = true ↔
      table.ParentSchemasCompatible mapping catalog position := by
  simp [Table.parentSchemasCompatible, Table.ParentSchemasCompatible]

/-- Decide a table's parent-schema fact with its executable check. -/
instance Table.decidableParentSchemasCompatible (mapping : ForeignKeyMapping) (catalog : Catalog) (position : Nat)
    (table : Table) : Decidable (table.ParentSchemasCompatible mapping catalog position) :=
  decidable_of_iff _ (table.parentSchemasCompatible_iff mapping catalog position)

/-- Check {name}`Database.ParentSchemasCompatible` at every table position. -/
def Database.parentSchemasCompatible (mapping : ForeignKeyMapping) (database : Database) : Bool :=
  database.everyTable fun position table => table.parentSchemasCompatible mapping database.catalog position

/-- For every mapping and database, the database schema check returns true exactly when every
table satisfies the schema atom. Proof sketch: apply the finite table traversal equivalence. -/
theorem Database.parentSchemasCompatible_iff (mapping : ForeignKeyMapping) (database : Database) :
    database.parentSchemasCompatible mapping = true ↔ database.ParentSchemasCompatible mapping :=
  database.everyTable_iff fun position table => table.parentSchemasCompatible_iff mapping database.catalog position

/-- Decide the database parent-schema fact with its executable check. -/
instance Database.decidableParentSchemasCompatible (mapping : ForeignKeyMapping) (database : Database) :
    Decidable (database.ParentSchemasCompatible mapping) :=
  decidable_of_iff _ (database.parentSchemasCompatible_iff mapping)

/-- For every table, mapping, position and catalog, the parent schemas are
compatible exactly when each declared parent is located and matches the catalog selection.
Proof sketch: unfold the table predicate. -/
theorem Table.ParentSchemasCompatible_iff (mapping : ForeignKeyMapping) (catalog : Catalog) (position : Nat)
    (table : Table) :
    table.ParentSchemasCompatible mapping catalog position ↔
      ∀ key ∈ table.shape.allForeignKeys,
        (mapping.parent position key).isLocated = true ∧ mapping.parent position key = catalog.parentLink key := Iff.rfl

/-- For every mapping and database, the database predicate holds exactly when
each table at its stored position has the corresponding property. Proof sketch:
unfold the database predicate and apply {name}`Database.EveryTable_iff`. -/
theorem Database.ParentSchemasCompatible_iff (mapping : ForeignKeyMapping) (database : Database) :
    database.ParentSchemasCompatible mapping ↔ ∀ position table, database.table position = some table →
      table.ParentSchemasCompatible mapping database.catalog position :=
  database.EveryTable_iff _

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

/-! Parent-schema compatibility through DROP, separately from row-reference transport.
The selected key must survive; retaining child and parent rows alone does not establish it. -/


/-- For any named parent found before a drop, keeping its position and its ordered eligible
indexes preserves the selected link with its position transported. This applies both to a
located comparison and a mismatch. Proof sketch: exact named lookup preserves the parent
definition, then equal index inputs preserve the existing key selector. -/
theorem Catalog.parentLink_drop_of_indexes {catalog : Catalog} {positions : List Nat}
    {key : ForeignKey} {parent : Nat} {shape : CatalogTable}
    (found : catalog.findTable key.table = some (parent, shape))
    (kept : !positions.contains parent)
    (indexes : (catalog.drop positions).parentIndexes (keptBelow positions parent) shape =
      catalog.parentIndexes parent shape) :
    (catalog.drop positions).parentLink key =
      (catalog.parentLink key).transport (keptBelow positions) := by
  have selected : (catalog.drop positions).parentKey (keptBelow positions parent) shape key =
      catalog.parentKey parent shape key := by
    simp only [Catalog.parentKey, indexes]
  simp only [Catalog.parentLink, Catalog.findTable_drop_kept found kept, found, selected]
  cases catalog.parentKey parent shape key <;> rfl

/-- For any database with compatible parent schemas, dropping objects preserves compatibility
under a transported mapping when each surviving declaration's supplied mapping and catalog
selection transport together. Removed child tables impose no condition. Rows are unrestricted;
dropping a supporting index can violate the selection premise. Proof sketch: every remaining
table is an old table at its transported position, and transport retains located comparisons. -/
theorem Database.ParentSchemasCompatible.drop {database : Database} {mapping : ForeignKeyMapping}
    (holds : database.ParentSchemasCompatible mapping) (positions : List Nat) (transported : ForeignKeyMapping)
    (mappingMoved : ∀ child table, database.table child = some table → !positions.contains child →
      ∀ key ∈ table.shape.allForeignKeys,
        transported.parent (keptBelow positions child) key = (mapping.parent child key).transport (keptBelow positions))
    (selection : ∀ child table, database.table child = some table → !positions.contains child →
      ∀ key ∈ table.shape.allForeignKeys,
        (database.catalog.drop positions).parentLink key =
          (database.catalog.parentLink key).transport (keptBelow positions)) :
    (database.drop positions).ParentSchemasCompatible transported := by
  rw [Database.ParentSchemasCompatible_iff] at holds ⊢
  intro position table present key declared
  obtain ⟨old, kept, rfl, found⟩ := Database.table_drop_cases present
  have previous := holds old table found key declared
  rw [Database.drop_catalog]
  rw [mappingMoved old table found kept key declared, selection old table found kept key declared]
  refine ⟨?_, congrArg (ParentLink.transport (keptBelow positions)) previous.2⟩
  have located := previous.1
  cases selected : mapping.parent old key with
  | located => rfl
  | missing | mismatch => simp only [selected, ParentLink.isLocated, Bool.false_eq_true] at located

/-- If a database has compatible parent schemas, keeping each surviving declaration's
named parent and ordered eligible indexes is sufficient for its selected link to transport
through DROP. Dropped child tables impose nothing. Proof sketch: compatibility rules out an
absent parent; apply the exact lookup and index frame to the found parent. -/
theorem Database.ParentSchemasCompatible.selection_drop {database : Database} {mapping : ForeignKeyMapping}
    (holds : database.ParentSchemasCompatible mapping) (positions : List Nat)
    (parents : ∀ child table, database.table child = some table → !positions.contains child →
      ∀ key ∈ table.shape.allForeignKeys, ∀ parent shape,
        database.catalog.findTable key.table = some (parent, shape) →
        !positions.contains parent ∧
        (database.catalog.drop positions).parentIndexes (keptBelow positions parent) shape =
          database.catalog.parentIndexes parent shape) :
    ∀ child table, database.table child = some table → !positions.contains child →
      ∀ key ∈ table.shape.allForeignKeys,
        (database.catalog.drop positions).parentLink key =
          (database.catalog.parentLink key).transport (keptBelow positions) := by
  rw [Database.ParentSchemasCompatible_iff] at holds
  intro child table present kept key declared
  have previous := holds child table present key declared
  cases found : database.catalog.findTable key.table with
  | none =>
    rw [previous.2] at previous
    cases view : database.catalog.findView key.table with
    | none => simp [Catalog.parentLink, found, view, ParentLink.isLocated] at previous
    | some pair =>
      obtain ⟨position, _⟩ := pair
      simp [Catalog.parentLink, found, view, ParentLink.isLocated] at previous
  | some pair =>
    obtain ⟨parent, shape⟩ := pair
    have facts := parents child table present kept key declared parent shape found
    exact Catalog.parentLink_drop_of_indexes found facts.1 facts.2

/-! Frame laws for parent-schema compatibility. They track parent definitions and ordered
eligible indexes independently of stored rows. -/


/-- The catalog inputs used to select one declaration's parent: the named parent has the
same position and definition, or is absent in both catalogs; when present, its eligible
indexes, including their order, agree. When no physical parent exists, the named view
has the same position or is absent in both catalogs. View bodies and stored rows are unrestricted. -/
structure ForeignKey.ParentSchemaFrame (key : ForeignKey) (before after : Catalog) : Prop where
  /-- The named parent has the same position and definition, or is absent in both catalogs. -/
  parent : after.findTable key.table = before.findTable key.table
  /-- Every parent found by the old catalog has the same ordered eligible indexes afterward. -/
  indexes : ∀ position shape, before.findTable key.table = some (position, shape) →
    after.parentIndexes position shape = before.parentIndexes position shape
  /-- Without a physical parent, both catalogs find the same view position or no view.
  Its definition can change. A present physical parent imposes no condition here. -/
  viewPosition : before.findTable key.table = none →
    (after.findView key.table).map Prod.fst = (before.findView key.table).map Prod.fst

/-- For every declaration and parent-schema frame, the catalogs select the same parent link.
Proof sketch: the parent definition gives rowid and named columns, and equal eligible indexes
make the existing parent-key selector return the same key. Without a physical parent,
the view-position equality preserves the missing or mismatched link. -/
theorem ForeignKey.ParentSchemaFrame.parentLink {key : ForeignKey} {before after : Catalog}
    (frame : key.ParentSchemaFrame before after) : after.parentLink key = before.parentLink key := by
  unfold Catalog.parentLink
  rw [frame.parent]
  cases found : before.findTable key.table with
  | none =>
    have views := frame.viewPosition found
    cases old : before.findView key.table <;> cases new : after.findView key.table <;> simp_all
  | some pair =>
    rcases pair with ⟨position, shape⟩
    have indexes := frame.indexes position shape found
    have selected : after.parentKey position shape key = before.parentKey position shape key := by
      simp only [Catalog.parentKey, indexes]
    simp only [selected]

/-- A table schema fact transfers when every new declaration is an old declaration, the
supplied parent mapping agrees for each one, and its named-parent definition, eligible indexes and absent-parent view position
are unchanged. Stored child and parent rows are unrestricted. -/
structure Table.ParentSchemaFrame (before after : Catalog) (oldMapping newMapping : ForeignKeyMapping)
    (oldPosition position : Nat) (oldTable table : Table) : Prop where
  /-- Each new declaration already occurs in the old table. -/
  declarations : ∀ key ∈ table.shape.allForeignKeys, key ∈ oldTable.shape.allForeignKeys
  /-- Each new declared mapping agrees with the corresponding old mapping. -/
  mapping : ∀ key ∈ table.shape.allForeignKeys,
    newMapping.parent position key = oldMapping.parent oldPosition key
  /-- Each new declaration has the same parent-definition, eligible-index and absent-parent view-position inputs. -/
  parents : ∀ key ∈ table.shape.allForeignKeys, key.ParentSchemaFrame before after

/-- For every table parent-schema fact and frame, the new table has that fact. Its stored
rows may all change. Proof sketch: copy each located mapping and its catalog-selection equality
through the corresponding parent-schema frame. -/
theorem Table.ParentSchemasCompatible.frame {before after : Catalog} {oldMapping newMapping : ForeignKeyMapping}
    {oldPosition position : Nat} {oldTable table : Table}
    (holds : oldTable.ParentSchemasCompatible oldMapping before oldPosition)
    (frame : Table.ParentSchemaFrame before after oldMapping newMapping oldPosition position oldTable table) :
    table.ParentSchemasCompatible newMapping after position := by
  intro key declared
  rw [frame.mapping key declared, (frame.parents key declared).parentLink]
  exact holds key (frame.declarations key declared)

/-- If every target table has a parent-schema frame from a source table and the source database
has compatible parent schemas, the target does too. Proof sketch: apply the table law at every
target table; neither frame nor schema fact reads stored rows. -/
theorem Database.ParentSchemasCompatible.frame {before after : Database} {oldMapping newMapping : ForeignKeyMapping}
    (holds : before.ParentSchemasCompatible oldMapping)
    (frames : ∀ position table, after.table position = some table →
      ∃ oldPosition oldTable, before.table oldPosition = some oldTable ∧
        Table.ParentSchemaFrame before.catalog after.catalog oldMapping newMapping oldPosition position oldTable table) :
    after.ParentSchemasCompatible newMapping := by
  intro position table present
  obtain ⟨oldPosition, oldTable, found, frame⟩ := frames position table present
  exact (holds oldPosition oldTable found).frame frame

/-- For every two databases with the same catalog, any compatible supplied mapping for the
first is compatible for the second, regardless of their rows. Proof sketch: each table in the
second has the same definition in the first, and schema compatibility reads only that definition.
-/
theorem Database.ParentSchemasCompatible.catalog_eq {before after : Database} {mapping : ForeignKeyMapping}
    (holds : before.ParentSchemasCompatible mapping) (same : after.catalog = before.catalog) :
    after.ParentSchemasCompatible mapping := by
  intro position table present key declared
  obtain ⟨shape, atShape, equal⟩ := Option.map_eq_some_iff.mp present
  subst table
  have found : before.table position = some { shape, rows := before.rows.getD position [] } := by
    simp only [Database.table, ← same, atShape, Option.map_some]
  simpa only [same] using holds position _ found key declared

/-! Appending catalog objects cannot replace a parent key that the old catalog already
selects. This supplies the common CREATE schema premise from the input schema atom. -/


/-- For any catalog extension, parent shape, position and foreign key, a parent key already
selected remains selected. Proof sketch: appended indexes follow the old indexes, so each
first successful search keeps its result; the rowid-alias shortcut does not read the catalog. -/
theorem Catalog.parentKey_append_of_some {catalog : Catalog} (extension : Catalog)
    {position : Nat} {shape : CatalogTable} {key : ForeignKey} {comparison : ParentKey}
    (selected : catalog.parentKey position shape key = some comparison) :
    (catalog ++ extension).parentKey position shape key = some comparison := by
  have grows : ∃ suffix, (catalog ++ extension).parentIndexes position shape =
      catalog.parentIndexes position shape ++ suffix := by
    refine ⟨extension.parentIndexes position {shape with primaryKey := [], uniqueKeys := []}, ?_⟩
    simp only [Catalog.parentIndexes, List.filterMap_append, List.append_assoc]
    simp
  obtain ⟨suffix, grows⟩ := grows
  let pick (indexes : List (Bool × List (Nat × Collation))) : Option ParentKey :=
    if key.referenced.isEmpty then
      (indexes.find? (·.1)).bind fun (_, index) =>
        if index.length == key.columns.length then some (.columns (key.columns.zip (index.map (·.1)))) else none
    else (indexes.findSome? fun (_, index) => matchIndex shape key index).map .columns
  have keep : ∀ named : Bool,
      (if key.columns.length == 1 && named then some ParentKey.rowid else pick (catalog.parentIndexes position shape)) = some comparison →
      (if key.columns.length == 1 && named then some ParentKey.rowid else pick ((catalog ++ extension).parentIndexes position shape)) = some comparison := by
    intro named selected
    split at selected
    · rename_i enabled
      simpa only [enabled, ↓reduceIte] using selected
    · rename_i disabled
      simp only [disabled, pick, grows] at selected ⊢
      split at selected
      · rename_i implicitKey
        simp only [implicitKey, ↓reduceIte, List.find?_append]
        cases found : (catalog.parentIndexes position shape).find? (·.1) with
        | none => simp [found] at selected
        | some pair => simpa [found] using selected
      · rename_i explicitKey
        simp only [explicitKey, List.findSome?_append]
        cases found : (catalog.parentIndexes position shape).findSome? (fun (_, index) => matchIndex shape key index) with
        | none => simp [found] at selected
        | some pairs => simpa [found] using selected
  apply keep
  exact selected

/-- For any extension and foreign key with a located parent comparison, catalog append
keeps that exact parent and comparison. Missing or mismatched parents are excluded. Proof
sketch: append keeps the first named-table lookup and its already-selected parent key. -/
theorem Catalog.parentLink_append_of_located {catalog : Catalog} (extension : Catalog)
    {key : ForeignKey} {position : Nat} {comparison : ParentKey}
    (located : catalog.parentLink key = .located position comparison) :
    (catalog ++ extension).parentLink key = .located position comparison := by
  unfold Catalog.parentLink at located ⊢
  cases found : catalog.findTable key.table with
  | none =>
    simp only [found] at located
    split at located <;> cases located
  | some pair =>
    rcases pair with ⟨parent, shape⟩
    rw [Catalog.findTable_append_of_some extension found]
    simp only [found] at located
    cases selected : catalog.parentKey parent shape key with
    | none => simp [selected] at located
    | some actual =>
      simp only [Catalog.parentKey_append_of_some extension selected]
      simpa only [selected] using located

/-- For any database with compatible parent schemas under a supplied mapping, appending
any catalog objects preserves the selected parent link of every old declaration. New
foreign-key declarations are outside this statement. Proof sketch: compatibility makes
each old link located, so append keeps its parent-table and parent-key searches. -/
theorem Database.ParentSchemasCompatible.selection_append {database : Database} {mapping : ForeignKeyMapping}
    (holds : database.ParentSchemasCompatible mapping) (extension : Catalog)
    (position : Nat) (table : Table) (found : database.table position = some table)
    (key : ForeignKey) (declared : key ∈ table.shape.allForeignKeys) :
    (database.catalog ++ extension).parentLink key = database.catalog.parentLink key := by
  have located : (database.catalog.parentLink key).isLocated = true := by
    rw [← (holds position table found key declared).2]
    exact (holds position table found key declared).1
  cases choice : database.catalog.parentLink key with
  | missing | mismatch => simp [choice, ParentLink.isLocated] at located
  | located parent comparison => exact Catalog.parentLink_append_of_located extension choice

end Belay.Sqlite.Model
