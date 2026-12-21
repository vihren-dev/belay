module

public import Belay.Sqlite.Model.Catalog.ValidDropLaws
import all Belay.Sqlite.Model.Catalog.ValidDropLaws
import all Belay.Sqlite.Model.Catalog.Database
import all Belay.Sqlite.Model.Catalog.Catalog
import Belay.Sqlite.Model.Catalog.CatalogValidLaws
import Belay.Sqlite.Model.Catalog.CatalogStepLaws

import all Belay.Sqlite.Model.Catalog.CatalogObjects
import Belay.Sqlite.Model.Catalog.ColumnReferenceLaws

public section

set_option doc.verso true

/-! Kept indexes and triggers require their tables to survive a drop. -/

namespace Belay.Sqlite.Model

/-- A drop is closed when neither a retained index nor a retained trigger
points at a removed table. These are the two parts of the definition.
Proof sketch: Pair the hypotheses for retained indexes and triggers. -/
theorem Catalog.DropClosed.of_kept {catalog : Catalog} {positions : List Nat}
    (indexes : ∀ place object index, catalog[place]? = some object → object.entry = .index index →
      place ∉ positions → index.table ∉ positions)
    (triggers : ∀ place object trigger, catalog[place]? = some object → object.entry = .trigger trigger →
      place ∉ positions → ∀ found table, catalog.findTable trigger.table = some (found, table) → found ∉ positions) :
    catalog.DropClosed positions := ⟨indexes, triggers⟩

/-- For every valid catalog, place and index at the place: the object at the position of the table of the
index is a table. Proof sketch: a valid catalog supports its index, and the support of an index
requires a table at the position ({name}`Catalog.tableAt`). -/
theorem Catalog.Valid.indexTable {limits : Limits} {catalog : Catalog} (valid : catalog.Valid limits)
    {place : Nat} {object : CatalogObject} {found : CatalogIndex} (atPlace : catalog[place]? = some object)
    (entry : object.entry = .index found) :
    ∃ owner table, catalog[found.table]? = some owner ∧ owner.entry = .table table := by
  have supported := valid.object (List.mem_of_getElem? atPlace)
  simp only [CatalogObject.supported, entry, Bool.and_eq_true] at supported
  unfold Catalog.tableAt at supported
  cases owner : catalog[found.table]? with
  | none => simp [owner] at supported
  | some owner' =>
    obtain ⟨ownerName, ownerEntry⟩ := owner'
    cases ownerEntry with
    | table table => exact ⟨_, table, rfl, rfl⟩
    | index _ | view _ => simp [owner] at supported
    | trigger _ => simp [owner] at supported

/-- For every valid catalog, position and object at the position whose entry is not a table: the
list of the position alone meets {name}`Catalog.DropClosed`. Proof sketch: the table of a kept index and
the table of a kept trigger are tables, and the position holds no table. -/
theorem Catalog.DropClosed.single {limits : Limits} {catalog : Catalog} (valid : catalog.Valid limits)
    {position : Nat} {object : CatalogObject} (atPosition : catalog[position]? = some object)
    (notTable : ∀ table, object.entry ≠ .table table) : catalog.DropClosed [position] := by
  refine ⟨fun place other index atPlace entry _ member => ?_,
    fun place other trigger atPlace entry _ target owner hfind member => ?_⟩
  · obtain ⟨_, _, atTable, tableEntry⟩ := valid.indexTable atPlace entry
    rw [List.mem_singleton.mp member, atPosition] at atTable
    cases atTable
    exact notTable _ tableEntry
  · obtain ⟨found, atTarget, targetEntry, _⟩ := Catalog.findTable_some catalog _ target owner hfind
    rw [List.mem_singleton.mp member, atPosition] at atTarget
    cases atTarget
    exact notTable _ targetEntry

/-- A successful lookup gives the catalog object at the returned position.
Proof sketch: Take the object lookup from the successful position search. -/
theorem Catalog.object_of_find {catalog : Catalog} {name : Identifier} {position : Nat} {object : CatalogObject}
    (found : catalog.find name = some (position, object)) : catalog[position]? = some object :=
  ((findPosition_eq_some_iff _ _ _ _).mp found).1

/-- For every catalog, name, position and trigger that {name}`Catalog.findTrigger` finds: the object of the
catalog at the position is that trigger. Proof sketch: the search finds a numbered object that passes
the test, and a numbered object has the object at its number. -/
theorem Catalog.findTrigger_some {catalog : Catalog} {name : Identifier} {position : Nat}
    {trigger : CatalogTrigger} (found : catalog.findTrigger name = some (position, trigger)) :
    ∃ object, catalog[position]? = some object ∧ object.entry = .trigger trigger := by
  unfold Catalog.findTrigger at found
  obtain ⟨⟨object, place⟩, inside, passes⟩ := List.exists_of_findSome?_eq_some found
  have located := List.mem_zipIdx_iff_getElem?.mp inside
  simp only at located passes
  cases entry : object.entry with
  | table _ | view _ => simp [entry] at passes
  | index _ => simp [entry] at passes
  | trigger found =>
    simp only [entry] at passes
    split at passes <;> try contradiction
    simp only [Option.some.injEq, Prod.mk.injEq] at passes
    obtain ⟨rfl, rfl⟩ := passes
    exact ⟨object, located, entry⟩

end Belay.Sqlite.Model
