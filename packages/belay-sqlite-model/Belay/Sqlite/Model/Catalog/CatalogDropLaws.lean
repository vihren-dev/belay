module

public import Belay.Sqlite.Model.Catalog.Catalog
public import Belay.Sqlite.Model.Catalog.CatalogDrop
public import Belay.Sqlite.Model.Catalog.CatalogObjects
import all Belay.Sqlite.Model.Catalog.Catalog
import all Belay.Sqlite.Model.Catalog.CatalogDrop
import all Belay.Sqlite.Model.Catalog.CatalogObjects

public section

set_option doc.verso true

/-! Removing catalog entries preserves the uniqueness of folded names. -/

namespace Belay.Sqlite.Model

/-- For every catalog and list of positions, the folded names of {name}`Catalog.drop` are a
sublist of the folded names of the catalog: a drop removes names and adds none. Proof
sketch: the folded names of the catalog are those of its {lit}`zipIdx`; a drop filters that
list and keeps each name, so its names are the map of a filtered list, a sublist. -/
theorem Catalog.foldedNames_drop_sublist (catalog : Catalog) (positions : List Nat) :
    (catalog.drop positions).foldedNames.Sublist catalog.foldedNames := by
  have kind : ∀ entry : CatalogEntry, (entry.afterDrop positions).isTrigger = entry.isTrigger := by
    intro entry; cases entry <;> rfl
  have whole : ((catalog.zipIdx.filter fun (pair : CatalogObject × Nat) => !pair.1.isTrigger).map
      fun (pair : CatalogObject × Nat) => pair.1.name.folded) = catalog.foldedNames := by
    simp only [Catalog.foldedNames]
    conv => rhs; rw [← List.zipIdx_map_fst 0 catalog]
    rw [List.filter_map, List.map_map]
    rfl
  rw [← whole]
  simp only [Catalog.drop, Catalog.foldedNames, List.filter_map, List.map_map]
  have same : ((fun (object : CatalogObject) => !object.isTrigger) ∘ fun (pair : CatalogObject × Nat) =>
      ({ pair.1 with entry := pair.1.entry.afterDrop positions } : CatalogObject)) =
      fun (pair : CatalogObject × Nat) => !pair.1.isTrigger := by
    funext pair; simp only [Function.comp, CatalogObject.isTrigger, kind]
  rw [same]
  exact (List.filter_sublist.filter _).map _

/-- For every catalog with unique folded names and every list of positions,
{name}`Catalog.drop` keeps the folded names unique. Proof sketch: a sublist of a list without
duplicates has none ({name}`Catalog.foldedNames_drop_sublist`). -/
theorem Catalog.NamesUnique.drop {catalog : Catalog} (unique : catalog.NamesUnique) (positions : List Nat) :
    (catalog.drop positions).NamesUnique :=
  (Catalog.foldedNames_drop_sublist catalog positions).nodup unique

end Belay.Sqlite.Model
