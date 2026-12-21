module

public import Belay.Sqlite.Model.Catalog.Catalog
public import Belay.Sqlite.Model.Catalog.ParentKeys
public import Belay.Sqlite.Model.Catalog.ParentKeyLookup
import all Belay.Sqlite.Model.Catalog.ColumnReferenceLaws
import all Belay.Sqlite.Model.Catalog.Catalog
import all Belay.Sqlite.Model.Catalog.CatalogObjects
import all Belay.Sqlite.Model.Catalog.ParentKeys
import all Belay.Sqlite.Model.Catalog.ParentKeyLookup
import Belay.Sqlite.Model.Catalog.AddColumnLookupLaws

public section

set_option doc.verso true

/-! ADD COLUMN and the name search of a catalog. The replaced table keeps its name and kind, so a
search by name finds the same position, and the parent indexes of any position are unchanged. -/

namespace Belay.Sqlite.Model

/-- For every list, position, element and function: if the function gives none for the element,
and gives none for the element of the list at the position or the list has no element there,
{lit}`List.filterMap` of the list with the element set at the position is that of the list. A
position past the end leaves the list as it is. Proof sketch: induction on the list; only the element at the
position changes, and both give none. -/
theorem filterMap_set_none {α β} (function : α → Option β) (element : α) (none : function element = .none) :
    ∀ (list : List α) (position : Nat), (list[position]?).bind function = .none →
      (list.set position element).filterMap function = list.filterMap function
  | [], _, _ => rfl
  | head :: rest, 0, old => by simp_all
  | head :: rest, position + 1, old => by
    simp only [List.set_cons_succ, List.filterMap_cons]
    rw [filterMap_set_none function element none rest position (by simpa using old)]

/-- For every catalog, two positions, column and table entry: the unique keys of a position for
the entry ({name}`Catalog.uniqueKeys`) are the same after {name}`Catalog.addColumn`. Proof
sketch: ADD COLUMN replaces a table entry by a table entry ({name}`filterMap_set_none`), and the
catalog adds to the keys only its unique indexes. -/
theorem Catalog.uniqueKeys_addColumn (catalog : Catalog) (target position : Nat) (column : CatalogColumn)
    (shape : CatalogTable) : (catalog.addColumn target column).uniqueKeys position shape = catalog.uniqueKeys position shape := by
  unfold Catalog.uniqueKeys
  congr 1
  unfold Catalog.addColumn
  split
  · rename_i name table found
    exact filterMap_set_none _ _ rfl catalog target (by simp [found])
  all_goals rfl

/-- For every catalog, target, column and name: the table found by name after
{name}`Catalog.addColumn` is the table found before, at the same position, with the column
appended when that position is the target. A catalog without a table at the target is unchanged.
Proof sketch: the replaced object keeps its name and kind, so the first-match search finds the
same position ({name}`findPosition_set_same`). -/
theorem Catalog.findTable_addColumn (catalog : Catalog) (target : Nat) (column : CatalogColumn) (name : Identifier) :
    (catalog.addColumn target column).findTable name = (catalog.findTable name).map fun (position, shape) =>
      (position, if position = target ∧ (catalog.tableAt target).isSome then
        {shape with columns := shape.columns ++ [column]} else shape) := by
  unfold Catalog.addColumn
  cases atTarget : catalog[target]? with
  | none =>
    have none : catalog.tableAt target = none := by simp [Catalog.tableAt, atTarget]
    simp [none]
  | some object =>
    obtain ⟨objectName, entry⟩ := object
    cases entry with
    | table shape =>
      have present : catalog.tableAt target = some shape := by simp [Catalog.tableAt, atTarget]
      simp only [Catalog.findTable, Catalog.find, present, Option.isSome_some, and_true]
      rw [findPosition_set_same _ _ catalog target _ atTarget (by simp [CatalogEntry.isTrigger, CatalogObject.isTrigger])]
      cases found : findPosition (fun object => object.name.sameName name && !object.isTrigger) catalog with
      | none => simp
      | some pair =>
        obtain ⟨index, object⟩ := pair
        by_cases here : index = target
        · subst here
          obtain ⟨atIndex, _, _⟩ := (findPosition_eq_some_iff _ _ _ _).mp found
          rw [atTarget, Option.some.injEq] at atIndex
          subst atIndex
          simp
        · obtain ⟨_, entry⟩ := object
          cases entry <;> simp [here]
    | view _ | index _ | trigger _ =>
      have none : catalog.tableAt target = none := by simp [Catalog.tableAt, atTarget]
      simp [none]

/-- For every function that gives none for each table entry, catalog, target and column: the
objects that the function keeps are the same after {name}`Catalog.addColumn`. Proof sketch: ADD
COLUMN replaces a table entry by a table entry ({name}`filterMap_set_none`). -/
theorem Catalog.filterMap_addColumn {β} (function : CatalogObject → Option β)
    (tables : ∀ name table, function {name, entry := .table table} = none) (catalog : Catalog) (target : Nat)
    (column : CatalogColumn) : (catalog.addColumn target column).filterMap function = catalog.filterMap function := by
  unfold Catalog.addColumn
  split
  · rename_i name table found
    exact filterMap_set_none function _ (tables _ _) catalog target (by simp [found, tables])
  all_goals rfl

/-- For every catalog, two positions, column and table entry: the parent indexes of a position for
the entry ({name}`Catalog.parentIndexes`) are the same after {name}`Catalog.addColumn`. Proof
sketch: the entry is an argument, and the catalog adds to the parent indexes only its indexes
({name}`Catalog.filterMap_addColumn`). -/
theorem Catalog.parentIndexes_addColumn (catalog : Catalog) (target position : Nat) (column : CatalogColumn)
    (shape : CatalogTable) :
    (catalog.addColumn target column).parentIndexes position shape = catalog.parentIndexes position shape := by
  unfold Catalog.parentIndexes
  rw [Catalog.filterMap_addColumn _ (fun _ _ => rfl)]

end Belay.Sqlite.Model
