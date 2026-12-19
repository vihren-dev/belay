module

public import Belay.Sqlite.Model.Catalog.Catalog
public import Belay.Sqlite.Model.Catalog.CatalogDrop
import all Belay.Sqlite.Model.Catalog.CatalogObjects
import all Belay.Sqlite.Model.Catalog.Catalog
import all Belay.Sqlite.Model.Catalog.ColumnReferenceLaws
import Belay.Sqlite.Model.Catalog.CatalogDropLaws
import Belay.Sqlite.Model.Catalog.LookupFailureLaws
import Belay.Sqlite.Model.Values.Core.IdentifierLaws

public section

set_option doc.verso true

/-! The unique-names rule of the catalog, and the theorems that resolution keeps it. -/

namespace Belay.Sqlite.Model

/-- For every catalog and name, {name}`Catalog.find` finds nothing exactly when the
folded name is not among the catalog's folded names. Proof sketch: rewrite with
{name}`findPosition_eq_none_iff`; the folded-name test fails for every object exactly
when the folded name is not in the mapped list. -/
theorem Catalog.find_eq_none_iff (catalog : Catalog) (name : Identifier) :
    catalog.find name = none ↔ name.folded ∉ catalog.foldedNames := by
  rw [Catalog.find, findPosition_eq_none_iff, Catalog.foldedNames]
  constructor
  · intro all named
    obtain ⟨object, kept, same⟩ := List.mem_map.mp named
    obtain ⟨member, live⟩ := List.mem_filter.mp kept
    have := all object member
    simp_all [Identifier.sameName_eq]
  · intro absent object member
    cases trigger : object.isTrigger
    · have different : object.name.folded ≠ name.folded := fun same =>
        absent (List.mem_map.mpr ⟨object, List.mem_filter.mpr ⟨member, by simp [trigger]⟩, same⟩)
      simp [Identifier.sameName_eq, different]
    · simp

/-- For every catalog, name, position and object that {name}`Catalog.find` returns, the object
is not a trigger: triggers have a namespace of their own. Proof sketch:
{name}`findPosition_eq_some_iff` gives the lookup test of the found object, and its second
conjunct is that the object is not a trigger. -/
theorem Catalog.find_not_trigger (catalog : Catalog) (name : Identifier) (position : Nat) (object : CatalogObject)
    (found : catalog.find name = some (position, object)) : object.isTrigger = false := by
  have ⟨_, test, _⟩ := (findPosition_eq_some_iff _ _ _ _).mp found
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at test
  exact test.2

/-- For every catalog, name, position and table entry that {name}`Catalog.findTable`
returns, the catalog has an object at that position with the table entry, whose
folded name is the folded given name. Proof sketch: the result comes from
{name}`Catalog.find`, and {name}`findPosition_eq_some_iff` gives the object at the
position and its passing name test. -/
theorem Catalog.findTable_some (catalog : Catalog) (name : Identifier) (position : Nat) (table : CatalogTable)
    (found : catalog.findTable name = some (position, table)) :
    ∃ object, catalog[position]? = some object ∧ object.entry = .table table ∧
      object.name.folded = name.folded := by
  unfold Catalog.findTable at found
  split at found <;> try contradiction
  rename_i object_position object_name hfind
  cases found
  have ⟨atPosition, test, _⟩ := (findPosition_eq_some_iff _ _ _ _).mp hfind
  simp only [Identifier.sameName_eq, Bool.and_eq_true, beq_iff_eq] at test
  exact ⟨_, atPosition, rfl, test.1⟩

/-- For every successful view lookup, its catalog position contains that view
definition. Proof sketch: unpack the shared named-object search and recover its
position with {name}`findPosition_eq_some_iff`. -/
theorem Catalog.findView_some {catalog : Catalog} {name : Identifier} {position : Nat}
    {view : CatalogView} (found : catalog.findView name = some (position, view)) :
    ∃ object, catalog[position]? = some object ∧ object.entry = .view view := by
  unfold Catalog.findView at found
  split at found <;> try contradiction
  rename_i place declared hfind
  cases found
  obtain ⟨atPosition, _, _⟩ := (findPosition_eq_some_iff _ _ _ _).mp hfind
  exact ⟨_, atPosition, rfl⟩

/-- How one statement may change the catalog. The catalog is the same; or one object
is appended whose name {name}`Catalog.find` does not find; or a trigger is appended, whose
name is in a namespace of its own; or the object at a position is replaced by one with the
same name and kind; or the objects at some positions are removed ({name}`Catalog.drop`); or a rename
replaces the catalog by one whose names are unique. -/
inductive CatalogStep (catalog : Catalog) : Catalog → Prop where
  /-- The catalog does not change. -/
  | same : CatalogStep catalog catalog
  /-- One object with an unused name is appended. -/
  | append (object : CatalogObject) (unused : catalog.find object.name = none) :
      CatalogStep catalog (catalog ++ [object])
  /-- One trigger is appended (ADR 0018, D5). -/
  | appendTrigger (object : CatalogObject) (trigger : object.isTrigger = true) :
      CatalogStep catalog (catalog ++ [object])
  /-- The object at a position gets another entry and keeps its name. -/
  | replace (position : Nat) (object : CatalogObject) (entry : CatalogEntry)
      (atPosition : catalog[position]? = some object) (kind : entry.isTrigger = object.entry.isTrigger) :
      CatalogStep catalog (catalog.set position { name := object.name, entry := entry })
  /-- The objects at the positions are removed, as DROP does. -/
  | remove (positions : List Nat) : CatalogStep catalog (catalog.drop positions)
  /-- A rename replaces the catalog by one that has unique folded names. -/
  | rewrite (renamed : Catalog) (unique : renamed.NamesUnique) : CatalogStep catalog renamed

/-- For all catalogs related by {name}`CatalogStep`, unique folded names before give
unique folded names after. Proof sketch: an unchanged catalog keeps its names; an
appended object has a folded name outside the list, by
{name}`Catalog.find_eq_none_iff`; a replaced object keeps its name, so the list of
folded names is the same; a removal keeps a sublist of the names
({name}`Catalog.NamesUnique.drop`); a rewrite carries the fact. -/
theorem CatalogStep.namesUnique (step : CatalogStep catalog after) (unique : catalog.NamesUnique) :
    after.NamesUnique := by
  cases step with
  | same => exact unique
  | rewrite _ renamed => exact renamed
  | remove positions => exact unique.drop positions
  | append object unused =>
    have absent := (Catalog.find_eq_none_iff _ _).mp unused
    unfold Catalog.NamesUnique Catalog.foldedNames at *
    rw [List.filter_append, List.map_append]
    refine List.nodup_append.mpr ⟨unique, ?_, ?_⟩
    · cases kind : object.isTrigger <;> simp [List.filter, kind]
    · intro a inner b appended
      cases kind : object.isTrigger <;> simp [List.filter, kind] at appended
      subst appended
      obtain ⟨x, kept, named⟩ := List.mem_map.mp inner
      intro same
      exact absent (List.mem_map.mpr ⟨x, kept, named.trans same⟩)
  | appendTrigger object trigger =>
    unfold Catalog.NamesUnique Catalog.foldedNames at *
    simpa [List.filter, trigger] using unique
  | replace position object entry atPosition kind =>
    have names : Catalog.foldedNames (catalog.set position { name := object.name, entry := entry }) =
        catalog.foldedNames := by
      unfold Catalog.foldedNames
      obtain ⟨bound, value⟩ := List.getElem?_eq_some_iff.mp atPosition
      rw [List.set_eq_take_append_cons_drop]
      simp only [bound, ↓reduceIte]
      conv => rhs; rw [← List.take_append_drop position catalog, List.drop_eq_getElem_cons bound, value]
      simp only [List.filter_append, List.filter_cons, CatalogObject.isTrigger, kind, List.map_append]
      split <;> simp
    simpa [Catalog.NamesUnique, names] using unique

/-- A view with a fresh name is a single catalog append.
Proof sketch: Use the append case with the view object and the failed name lookup. -/
theorem CatalogStep.createView {catalog : Catalog} {name : Identifier} (view : CatalogView)
    (fresh : catalog.find name = none) : CatalogStep catalog (catalog.createView name view) :=
  .append { name, entry := .view view } fresh

/-- Creating a trigger appends one trigger object to the catalog.
Proof sketch: Use the trigger append case, which needs no fresh table name. -/
theorem CatalogStep.createTrigger (catalog : Catalog) (name : Identifier) (trigger : CatalogTrigger) :
    CatalogStep catalog (catalog.createTrigger name trigger) :=
  .appendTrigger { name, entry := .trigger trigger } rfl

/-- Creating a table with a fresh name appends one table object.
Proof sketch: Use the append case with the table object and the failed name lookup. -/
theorem CatalogStep.createTable {catalog : Catalog} {name : Identifier} (table : CatalogTable)
    (fresh : catalog.find name = none) : CatalogStep catalog (catalog.createTable name table) :=
  .append { name, entry := .table table } fresh

/-- Creating an index with a fresh name appends one index object.
Proof sketch: Use the append case with the index object and the failed name lookup. -/
theorem CatalogStep.createIndex {catalog : Catalog} {name : Identifier} (index : CatalogIndex)
    (fresh : catalog.find name = none) : CatalogStep catalog (catalog.createIndex name index) :=
  .append { name, entry := .index index } fresh

/-- Adding a column to a table found by name replaces its entry at the same position. -/
theorem CatalogStep.addColumn {catalog : Catalog} {name : Identifier} {position : Nat}
    {table : CatalogTable} (column : CatalogColumn) (found : catalog.findTable name = some (position, table)) :
    CatalogStep catalog (catalog.addColumn position column) := by
  obtain ⟨⟨name, entry⟩, atPosition, eq, _⟩ := Catalog.findTable_some _ _ _ _ found
  cases eq
  simp only [Catalog.addColumn, atPosition]
  exact .replace _ _ _ atPosition rfl

end Belay.Sqlite.Model
