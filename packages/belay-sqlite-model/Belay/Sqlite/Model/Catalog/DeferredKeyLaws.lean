module

public import Belay.Sqlite.Model.Catalog.ParentKeyLookup
import all Belay.Sqlite.Model.Catalog.ParentKeyLookup

public section

set_option doc.verso true

namespace Belay.Sqlite.Model

/-- For every list, position and function that keeps the value of a function, the list after
{lit}`List.modify` has the same values of the function. Proof sketch: compare the elements at each
position. -/
theorem map_modify (items : List α) (position : Nat) (change : α → α) (value : α → β)
    (keeps : ∀ item, value (change item) = value item) : (items.modify position change).map value = items.map value := by
  apply List.ext_getElem?
  intro place
  simp only [List.getElem?_map, List.getElem?_modify]
  by_cases same : position = place
  · subst same; cases items[position]? <;> simp [keeps]
  · simp [same]

/-- For every list, function of a position and an element, and function on the elements whose value the first function keeps for each position, the values on {lit}`List.mapIdx` of the list are the values on the list. Proof sketch: compare the elements at each position.  -/
theorem map_mapIdx (items : List α) (change : Nat → α → α) (value : α → β)
    (keeps : ∀ place item, value (change place item) = value item) : (items.mapIdx change).map value = items.map value := by
  apply List.ext_getElem?
  intro place
  simp only [List.getElem?_map, List.getElem?_mapIdx]
  cases items[place]? <;> simp [keeps]

/-- Deferring the last foreign key preserves any projection of a column
that ignores its foreign keys. It leaves keys, alias and table options alone.
Proof sketch: Split on where the last key is stored. For a column key, the hypothesis preserves the mapped value at the modified position. -/
theorem CatalogTable.deferLast_preserves {α : Type} (table : CatalogTable) (deferred : Bool)
    (value : CatalogColumn → α) (keeps : ∀ column keys, value { column with foreignKeys := keys } = value column) :
    (table.deferLast deferred).columns.map value = table.columns.map value ∧
      (table.deferLast deferred).primaryKey = table.primaryKey ∧
      (table.deferLast deferred).uniqueKeys = table.uniqueKeys ∧ (table.deferLast deferred).rowidAlias = table.rowidAlias ∧
      (table.deferLast deferred).withoutRowid = table.withoutRowid ∧ (table.deferLast deferred).strict = table.strict := by
  unfold CatalogTable.deferLast
  split
  · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  · split
    · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
    · exact ⟨map_modify _ _ _ _ fun column => keeps column _, rfl, rfl, rfl, rfl, rfl⟩

end Belay.Sqlite.Model
