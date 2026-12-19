module

import Belay.Sqlite.Model.Values.Core.IdentifierLaws

import all Belay.Sqlite.Model.Catalog.CatalogObjects
public import Belay.Sqlite.Model.Catalog.CatalogObjects

public section

set_option doc.verso true

/-! Changing items without changing their tests preserves the position of a match. -/

namespace Belay.Sqlite.Model

/-- For every test, indexed map and list: if the map keeps the result of the test, the first item that passes
the test in the mapped list is the first item in the list that passes it, mapped, at the same place. Proof
sketch: induction over the list, with the shifted map for the tail ({lit}`List.mapIdx_cons`). -/
theorem findPosition_mapIdx {α : Type} (test : α → Bool) (move : Nat → α → α)
    (same : ∀ slot item, test (move slot item) = test item) (items : List α) :
    findPosition test (items.mapIdx move) = (findPosition test items).map fun (slot, item) => (slot, move slot item) := by
  induction items generalizing move with
  | nil => simp [findPosition]
  | cons item rest ih =>
    have tail := ih (fun slot => move (slot + 1)) (fun slot other => same (slot + 1) other)
    rw [List.mapIdx_cons]
    simp only [findPosition, same 0 item]
    by_cases passes : test item = true
    · simp [passes]
    · simp [passes, tail, Option.map_map, Function.comp_def]

/-- For every test and list: the item that {lit}`findPosition` finds is at the place that it gives and passes the
test. Proof sketch: induction over the list. -/
theorem findPosition_spec {α : Type} (test : α → Bool) (items : List α) {slot : Nat} {item : α}
    (found : findPosition test items = some (slot, item)) : items[slot]? = some item ∧ test item = true := by
  induction items generalizing slot with
  | nil => simp [findPosition] at found
  | cons head rest ih =>
    simp only [findPosition] at found
    by_cases passes : test head = true
    · simp only [passes, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at found
      obtain ⟨rfl, rfl⟩ := found
      simpa using passes
    · simp only [passes, Bool.false_eq_true, ↓reduceIte, Option.map_eq_some_iff, Prod.exists] at found
      obtain ⟨before, found', inRest, rfl, rfl⟩ := found
      have := ih inRest
      simpa using this

/-- For every catalog and two names that are the same name for SQLite (equal after ASCII lowercase,
{name}`Identifier.sameName`), the catalog finds the same table for both. The formula says nothing of names that differ
after ASCII lowercase, such as {lit}`É` and {lit}`é`. Proof sketch: the lookup tests {name}`Identifier.sameName` of
each object with the name, and the test with a name equals the test with the other name when the two names have equal
folds. -/
theorem Catalog.findTable_sameName (catalog : Catalog) (left right : Identifier) (same : left.sameName right = true) :
    catalog.findTable left = catalog.findTable right := by
  have folds : left.folded = right.folded := by simpa [Identifier.sameName_eq] using same
  have test : ∀ object : CatalogObject, object.name.sameName left = object.name.sameName right := by
    intro object
    simp [Identifier.sameName_eq, folds]
  simp [Catalog.findTable, Catalog.find, test]

/-- For every list of columns with distinct ASCII-folded names, and every column in
that list, its name resolves to a position containing that column. Without the distinct-name
hypothesis, an earlier column can shadow it. Proof sketch: induction on the list; distinct
names make lookup skip each earlier column. -/
theorem column_lookup_of_member (columns : List CatalogColumn) (column : CatalogColumn)
    (unique : (columns.map (·.name.folded)).Nodup) (member : column ∈ columns) :
    ∃ index, columnPosition columns column.name = some index ∧ columns[index]? = some column := by
  induction columns with
  | nil => simp at member
  | cons head tail ih =>
    rcases List.mem_cons.mp member with same | later
    · subst same
      exact ⟨0, by simp [columnPosition, findPosition], rfl⟩
    · have uniqueTail := (List.nodup_cons.mp unique).2
      have absent := (List.nodup_cons.mp unique).1
      have differs : head.name.sameName column.name = false := by
        simp only [Identifier.sameName_eq, beq_eq_false_iff_ne]
        intro eq
        apply absent
        change head.name.folded ∈ tail.map (·.name.folded)
        rw [eq]
        exact List.mem_map_of_mem later
      obtain ⟨index, lookup, atIndex⟩ := ih uniqueTail later
      refine ⟨index + 1, ?_, by simpa using atIndex⟩
      simp only [columnPosition, findPosition, differs, Bool.false_eq_true, ite_false, Option.map_map]
      simp only [columnPosition] at lookup
      cases found : findPosition (fun c => c.name.sameName column.name) tail with
      | none => simp [found] at lookup
      | some pair => simpa [found] using lookup

end Belay.Sqlite.Model
