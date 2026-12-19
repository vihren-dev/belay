module

import Belay.Sqlite.Model.Catalog.LookupPositionLaws
import Belay.Sqlite.Model.Values.Core.IdentifierLaws
import all Belay.Sqlite.Model.Catalog.Catalog
import all Belay.Sqlite.Model.Catalog.CatalogObjects
import all Belay.Sqlite.Model.Catalog.ParentKeyLookup
public import Belay.Sqlite.Model.Catalog.ParentKeyLookup

public section

set_option doc.verso true

namespace Belay.Sqlite.Model

/-- For every catalog, indexed change of objects that keeps the name and whether each object is a trigger, and name: the
first table, view or index with the name in the changed catalog is the first one in the catalog, at the same
place, with the change applied. The lookup skips triggers, so a rewrite that keeps names and the trigger test keeps
every lookup by name; the formula does not distinguish tables, views and indexes. Proof sketch: {name}`findPosition_mapIdx`. -/
theorem Catalog.find_mapIdx (catalog : Catalog) (move : Nat → CatalogObject → CatalogObject)
    (name : ∀ slot object, (move slot object).name = object.name)
    (trigger : ∀ slot object, (move slot object).isTrigger = object.isTrigger) (lookup : Identifier) :
    Catalog.find (catalog.mapIdx move) lookup =
      (catalog.find lookup).map fun (slot, object) => (slot, move slot object) := by
  unfold Catalog.find
  exact findPosition_mapIdx _ _ (fun slot object => by simp [name, trigger]) catalog

/-- An object is a trigger exactly when its entry is a trigger.
Proof sketch: unfold the two trigger tests and inspect the entry. -/
theorem CatalogObject.isTrigger_eq (object : CatalogObject) :
    object.isTrigger = match object.entry with
    | .trigger _ => true
    | _ => false := by
  cases object with
  | mk name entry => cases entry <;> rfl

/-- For every successful lookup, the object is at the reported position
and the lookup name matches the object name. Proof sketch: specialize
{name}`findPosition_spec` and use symmetry of folded name comparison. -/
theorem Catalog.find_named {catalog : Catalog} {name : Identifier} {slot : Nat} {object : CatalogObject}
    (found : catalog.find name = some (slot, object)) :
    catalog[slot]? = some object ∧ name.sameName object.name = true := by
  have spec := findPosition_spec _ catalog (show findPosition _ catalog = some (slot, object) from found)
  rw [Identifier.sameName_comm]
  exact ⟨spec.1, (Bool.and_eq_true _ _ |>.mp spec.2).1⟩

/-- For any catalog and table, the parent candidates are the eligible primary key,
the declared unique keys and the unique nonpartial indexes on columns of that table.
Proof sketch: unfold {name}`Catalog.parentIndexes`. -/
theorem Catalog.parentIndexes_eq (catalog : Catalog) (position : Nat) (table : CatalogTable) :
    catalog.parentIndexes position table =
      let ofColumns (positions : List Nat) :=
        positions.map fun column => (column, (table.columns[column]?.map (·.collation)).getD .binary)
      let primary := if table.primaryKey.isEmpty || (table.rowidAlias.isSome && table.primaryKey == table.rowidAlias.toList)
        then [] else [(true, ofColumns table.primaryKey)]
      primary ++ table.uniqueKeys.map (fun key => (false, ofColumns key)) ++
        catalog.filterMap fun object => match object.entry with
          | .index index =>
            if index.table != position || !index.unique || index.filter.isSome then none
            else (index.keys.mapM fun (key : IndexKey) => match key.term with
              | .column column => some (column, key.collation)
              | .expression _ => none).map (false, ·)
          | .table _ | .view _ | .trigger _ => none := by rfl

/-- Two catalogs that supply the same parent indexes for a given table and
position select the same parent key for each foreign key there.
Proof sketch: rewrite the index list in {name}`Catalog.parentKey`. -/
theorem Catalog.parentKey_of_indexes {left right : Catalog} {slot : Nat} {table : CatalogTable}
    (same : left.parentIndexes slot table = right.parentIndexes slot table) (key : ForeignKey) :
    left.parentKey slot table key = right.parentKey slot table key := by
  unfold Catalog.parentKey
  rw [same]

/-- For every catalog and foreign key, the first object with the referenced
name determines the link. A table needs a matching key, a view gives a
mismatch and other entries give no parent. Proof sketch: split the common
lookup of the table and view, then inspect the entry. -/
theorem Catalog.parentLink_eq (catalog : Catalog) (key : ForeignKey) :
    catalog.parentLink key =
      match catalog.find key.table with
      | some (slot, {entry := .table table, ..}) =>
        match catalog.parentKey slot table key with
        | some parent => .located slot parent
        | none => .mismatch slot
      | some (slot, {entry := .view _, ..}) => .mismatch slot
      | _ => .missing := by
  unfold Catalog.parentLink Catalog.findTable Catalog.findView
  rcases catalog.find key.table with _ | ⟨slot, name, entry⟩
  · rfl
  · cases entry <;> rfl

end Belay.Sqlite.Model
