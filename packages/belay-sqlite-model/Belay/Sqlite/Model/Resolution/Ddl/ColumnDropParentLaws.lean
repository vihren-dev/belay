module

import Belay.Sqlite.Model.Catalog.ParentCoverageLaws
import Belay.Sqlite.Model.Resolution.Ddl.ColumnDropKeyLaws
import all Belay.Sqlite.Model.Resolution.Ddl.ColumnDropCatalog
import all Belay.Sqlite.Model.Resolution.Ddl.ColumnDropKeys
public import Belay.Sqlite.Model.Resolution.Ddl.ColumnDropCatalog

public section

set_option doc.verso true

/-! What a foreign key finds after ALTER TABLE DROP COLUMN (ADR 0019, D4): a foreign key that does not name
the table with the dropped column finds the same parent table, with the same parent key, as before. The drop
changes only the table at the position and the indexes of that table, and the lookup of a parent by the name
of another table reads neither. -/

namespace Belay.Sqlite.Model

/-- For every position, index, slot and object: the drop keeps the name of the object. Proof sketch: the drop
changes only the entry of a table at the dropped position and the entry of an index, and it leaves the name field
as it is. -/
@[simp] theorem CatalogObject.name_dropColumn (position index slot : Nat) (object : CatalogObject) :
    (object.dropColumn position index slot).name = object.name := by
  rcases object with ⟨name, entry⟩
  cases entry with
  | table _ => by_cases at_position : slot = position <;> simp [CatalogObject.dropColumn, at_position]
  | index _ | view _ | trigger _ => simp [CatalogObject.dropColumn]

/-- For every position, index, slot and object: the object after the drop is a trigger exactly when the object is
a trigger. The formula says nothing about the other kinds of object. Proof sketch: the drop changes only the entry
of a table or an index, and neither is a trigger. -/
@[simp] theorem CatalogObject.isTrigger_dropColumn (position index slot : Nat) (object : CatalogObject) :
    (object.dropColumn position index slot).isTrigger = object.isTrigger := by
  rcases object with ⟨name, entry⟩
  cases entry with
  | table _ =>
    by_cases at_position : slot = position <;>
      simp [CatalogObject.dropColumn, CatalogObject.isTrigger_eq, at_position]
  | index _ | view _ | trigger _ => simp [CatalogObject.dropColumn, CatalogObject.isTrigger_eq]

/-- For every catalog, position, index and name: the first table, view or index with the name in the catalog
after the drop is the one that is first before it, at the same place, with the drop applied. Proof sketch: the
instance of {name}`Catalog.find_mapIdx` for {name}`CatalogObject.dropColumn`, which keeps names and kinds. -/
theorem Catalog.find_dropColumn (catalog : Catalog) (position index : Nat) (name : Identifier) :
    (catalog.dropColumn position index).find name =
      (catalog.find name).map fun (slot, object) => (slot, object.dropColumn position index slot) :=
  Catalog.find_mapIdx catalog _ (fun _ _ => by simp) (fun _ _ => by simp) name

/-- For every catalog, two different positions, index, table and key: the indexes of the table at the other
position that a parent key can use are the same after the drop. Proof sketch: an object stays as it is unless it
is the table at the dropped position or an index of that table, and neither is an index of the other table. -/
theorem Catalog.parentIndexes_dropColumn_other (catalog : Catalog) {position other : Nat} (index : Nat)
    (table : CatalogTable) (different : other ≠ position) :
    (catalog.dropColumn position index).parentIndexes other table = catalog.parentIndexes other table := by
  have key := List.filterMap_mapIdx_eq_map catalog (CatalogObject.dropColumn position index)
    (fun object => match object.entry with
      | .index definition =>
        if definition.table != other || !definition.unique || definition.filter.isSome then none
        else (definition.keys.mapM fun (key : IndexKey) => match key.term with
          | .column column => some (column, key.collation)
          | .expression _ => none).map (false, ·)
      | .table _ | .view _ | .trigger _ => none)
    (fun object => match object.entry with
      | .index definition =>
        if definition.table != other || !definition.unique || definition.filter.isSome then none
        else (definition.keys.mapM fun (key : IndexKey) => match key.term with
          | .column column => some (column, key.collation)
          | .expression _ => none).map (false, ·)
      | .table _ | .view _ | .trigger _ => none) id ?_
  · rw [List.map_id] at key
    rw [Catalog.parentIndexes_eq, Catalog.parentIndexes_eq]
    unfold Catalog.dropColumn
    dsimp only
    congr 1
  · intro slot object
    rcases object with ⟨name, entry⟩
    cases entry with
    | table _ => by_cases at_position : slot = position <;> simp [CatalogObject.dropColumn, at_position]
    | index definition =>
      by_cases onTable : definition.table = position
      · simp [CatalogObject.dropColumn, CatalogIndex.dropColumn, onTable, Ne.symm different]
      · simp [CatalogObject.dropColumn, onTable, CatalogIndex.dropColumn]
    | view _ => simp [CatalogObject.dropColumn]
    | trigger _ => simp [CatalogObject.dropColumn]

/-- For every catalog, position, index, object at the position and foreign key: if the key does not name the
object by its table name, the parent that the key finds after the drop is the parent that it finds before it.
Proof sketch: the first object with the name of the key is at the same place after the drop
({name}`Catalog.find_dropColumn`) and is not at the dropped position, where the name does not fit; there it is
unchanged unless it is an index, which no parent lookup uses, and its parent indexes are the same
({name}`Catalog.parentIndexes_dropColumn_other`). -/
theorem Catalog.parentLink_dropColumn (catalog : Catalog) {position : Nat} (index : Nat) {object : CatalogObject}
    (at_position : catalog[position]? = some object) (key : ForeignKey)
    (other : key.table.sameName object.name = false) :
    (catalog.dropColumn position index).parentLink key = catalog.parentLink key := by
  have found := Catalog.find_dropColumn catalog position index key.table
  have keyed : ∀ slot, Catalog.parentKey (catalog.dropColumn position index) slot = Catalog.parentKey catalog slot ∨
      slot = position := by
    intro slot
    by_cases same : slot = position
    · exact Or.inr same
    · refine Or.inl ?_
      funext parent key
      exact Catalog.parentKey_of_indexes (Catalog.parentIndexes_dropColumn_other catalog index parent same) key
  rw [Catalog.parentLink_eq, Catalog.parentLink_eq]
  rcases hold : catalog.find key.table with _ | ⟨slot, found_object⟩
  · simp [found, hold]
  · have spec := Catalog.find_named hold
    have different : slot ≠ position := by
      intro same
      subst same
      rw [at_position] at spec
      obtain ⟨same_object, named⟩ := spec
      cases Option.some.inj same_object
      simp [named] at other
    rcases found_object with ⟨name, entry⟩
    cases entry with
    | table parent =>
      rw [found, hold]
      simp only [Option.map_some, CatalogObject.dropColumn, different, ↓reduceIte]
      rcases keyed slot with same | same
      · rw [same]
      · exact absurd same different
    | index _ => simp [found, hold, CatalogObject.dropColumn]
    | view _ => simp [found, hold, CatalogObject.dropColumn]
    | trigger _ => simp [found, hold, CatalogObject.dropColumn]

end Belay.Sqlite.Model
