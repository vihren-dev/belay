module

public import Belay.Sqlite.Model.Catalog.CatalogData
public import Belay.Sqlite.Model.Catalog.DatabaseData
import Belay.Sqlite.Model.Catalog.CatalogLookupLaws
import all Belay.Sqlite.Model.Catalog.CatalogData
import all Belay.Sqlite.Model.Catalog.CatalogLookupLaws
import all Belay.Sqlite.Model.Catalog.DatabaseData

public section

set_option doc.verso true

/-! Adding a column preserves view lookup. -/

namespace Belay.Sqlite.Model

/-- For every test, replacement, list and position that holds an element with the same test
result as the replacement: searching the list with the element replaced finds the same position,
with the replacement when that position is the replaced one. Proof sketch: induction on the list;
the head either passes the test or the search continues with the tail. -/
theorem findPosition_set_same {α} (test : α → Bool) (replacement : α) :
    ∀ (items : List α) (position : Nat) (old : α), items[position]? = some old → test replacement = test old →
      findPosition test (items.set position replacement) =
        (findPosition test items).map fun (index, item) => (index, if index = position then replacement else item)
  | [], _, _, present, _ => by simp at present
  | head :: rest, 0, old, present, same => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at present
    subst present
    by_cases passes : test head = true
    · simp [findPosition, passes, same]
    · have fails : test head = false := by simpa using passes
      have failsNew : test replacement = false := by rw [same, fails]
      simp [findPosition, fails, failsNew, Option.map_map, Function.comp_def]
  | head :: rest, position + 1, old, present, same => by
    by_cases passes : test head = true
    · simp [findPosition, passes]
    · have fails : test head = false := by simpa using passes
      have inner := findPosition_set_same test replacement rest position old (by simpa using present) same
      simp [findPosition, fails, inner, Option.map_map, Function.comp_def]

/-- For every catalog, target, column and name: the view found by name after {name}`Catalog.addColumn`
is the view found before. The replaced object is a table that keeps its name, so a name that finds a
view finds the same view, and a name that finds a table or nothing finds no view. Proof sketch: the
first-match search finds the same position ({name}`findPosition_set_same`), and the object there is a
view only if it was not the replaced table. -/
theorem Catalog.findView_addColumn (catalog : Catalog) (target : Nat) (column : CatalogColumn) (name : Identifier) :
    (catalog.addColumn target column).findView name = catalog.findView name := by
  unfold Catalog.addColumn
  split
  · rename_i objectName table atTarget
    unfold Catalog.findView Catalog.find
    rw [findPosition_set_same _ _ catalog target _ atTarget (by simp [CatalogEntry.isTrigger, CatalogObject.isTrigger])]
    cases located : findPosition (fun object => object.name.sameName name && !object.isTrigger) catalog with
    | none => rfl
    | some pair =>
      obtain ⟨index, object⟩ := pair
      by_cases here : index = target
      · subst here
        obtain ⟨atIndex, _, _⟩ := (findPosition_eq_some_iff _ _ _ _).mp located
        rw [atTarget, Option.some.injEq] at atIndex
        subst atIndex
        simp
      · obtain ⟨_, entry⟩ := object
        cases entry <;> simp [here]
  all_goals rfl

/-! ADD COLUMN and the name search of a catalog. The replaced table keeps its name and kind, so a
search by name finds the same position, and the parent indexes of any position are unchanged. -/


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

/-! ADD COLUMN and the selection of a parent key. The new column is the last of its table, so a
foreign key that already selects its parent key selects it again, as long as the selection
reads only the old columns. -/


/-- For every catalog, position, table entry and column: if every column position of every parent
index of the entry is below its width, the parent indexes of the entry with the column appended are
the same. Proof sketch: only the collation lookups read the columns, and a position below the width
reads the same column. -/
theorem Catalog.parentIndexes_appendColumn (catalog : Catalog) (position : Nat) (shape : CatalogTable)
    (column : CatalogColumn)
    (below : ∀ entry ∈ catalog.parentIndexes position shape, ∀ pair ∈ entry.2, pair.1 < shape.columns.length) :
    catalog.parentIndexes position {shape with columns := shape.columns ++ [column]} =
      catalog.parentIndexes position shape := by
  have cols : ∀ positions : List Nat, (∀ place ∈ positions, place < shape.columns.length) →
      positions.map (fun place => (place, ((shape.columns ++ [column])[place]?.map (·.collation)).getD Collation.binary)) =
        positions.map (fun place => (place, (shape.columns[place]?.map (·.collation)).getD Collation.binary)) := by
    intro positions inside
    apply List.map_congr_left
    intro place member
    simp [List.getElem?_append_left (inside place member)]
  unfold Catalog.parentIndexes at below ⊢
  simp only [] at below ⊢
  have unique : ∀ key ∈ shape.uniqueKeys, ∀ place ∈ key, place < shape.columns.length := by
    intro key member place inside
    exact below (false, List.map _ key)
      (by simp only [List.mem_append, List.mem_map]; exact Or.inl (Or.inr ⟨key, member, rfl⟩))
      (place, _) (List.mem_map.mpr ⟨place, inside, rfl⟩)
  have uniques : shape.uniqueKeys.map (fun key => (false, key.map fun place =>
      (place, ((shape.columns ++ [column])[place]?.map (·.collation)).getD Collation.binary))) =
      shape.uniqueKeys.map (fun key => (false, key.map fun place =>
        (place, (shape.columns[place]?.map (·.collation)).getD Collation.binary))) :=
    List.map_congr_left fun key member => by rw [cols key (unique key member)]
  rw [uniques]
  congr 2
  split
  · rfl
  · rename_i notEmpty
    have bound : ∀ place ∈ shape.primaryKey, place < shape.columns.length := by
      intro place member
      refine below (true, shape.primaryKey.map fun place =>
        (place, (shape.columns[place]?.map (·.collation)).getD Collation.binary)) ?_ (place, _)
        (List.mem_map.mpr ⟨place, member, rfl⟩)
      simp [notEmpty]
    rw [cols shape.primaryKey bound]

/-- For every two functions and list: if the functions agree on every element, mapping the list in
{name}`Option` with either gives the same result. Proof sketch: induction on the list. -/
theorem mapM_option_congr {α β} (first second : α → Option β) :
    ∀ (items : List α), (∀ item ∈ items, first item = second item) → items.mapM first = items.mapM second
  | [], _ => rfl
  | item :: rest, same => by
    simp only [List.mapM_cons, same item (by simp),
      mapM_option_congr first second rest fun other member => same other (by simp [member])]

/-- For every two functions and list: if the functions agree on every element, the first result
of {name}`List.findSome?` with either is the same. Proof sketch: induction on the list. -/
theorem findSome?_option_congr {α β} (first second : α → Option β) :
    ∀ (items : List α), (∀ item ∈ items, first item = second item) → items.findSome? first = items.findSome? second
  | [], _ => rfl
  | item :: rest, same => by
    simp only [List.findSome?_cons, same item (by simp),
      findSome?_option_congr first second rest fun other member => same other (by simp [member])]

/-- For every table entry, column, foreign key and parent index whose column positions are all
below the width of the entry: matching the key to the index in the entry with the column appended
({name}`matchIndex`) gives the same result. Proof sketch: matching reads the parent columns only
through the index positions, and a position below the width reads the same column. -/
theorem matchIndex_appendColumn (shape : CatalogTable) (column : CatalogColumn) (key : ForeignKey)
    (index : List (Nat × Collation)) (below : ∀ pair ∈ index, pair.1 < shape.columns.length) :
    matchIndex {shape with columns := shape.columns ++ [column]} key index = matchIndex shape key index := by
  unfold matchIndex
  split
  · rfl
  · apply mapM_option_congr
    intro pair member
    obtain ⟨place, collation⟩ := pair
    simp [List.getElem?_append_left (below _ member)]

/-- The condition for a located parent to keep its key when a column is appended to it: its rowid
alias, if any, is a column, and each column position of each parent index
({name}`Catalog.parentIndexes`) is below its width. Without it the new column could become the alias
or a column of an index. -/
def CatalogTable.SelectionBelow (catalog : Catalog) (position : Nat) (shape : CatalogTable) : Prop :=
  (∀ alias, shape.rowidAlias = some alias → alias < shape.columns.length) ∧
    ∀ entry ∈ catalog.parentIndexes position shape, ∀ pair ∈ entry.2, pair.1 < shape.columns.length

/-- For every two catalogs, position, table entry, column and foreign key: if the parent indexes of
the entry with the column appended in the second catalog are those of the entry in the first, and the
selection reads only columns below the width ({name}`CatalogTable.SelectionBelow`), the parent key of
the key in the entry with the column appended is the parent key of the key in the entry. Proof
sketch: the alias test and the index search ({name}`matchIndex_appendColumn`) read the same
columns. -/
theorem Catalog.parentKey_appendColumn (catalog next : Catalog) (position : Nat) (shape : CatalogTable)
    (column : CatalogColumn) (key : ForeignKey)
    (indexes : next.parentIndexes position {shape with columns := shape.columns ++ [column]} =
      catalog.parentIndexes position shape)
    (below : shape.SelectionBelow catalog position) :
    next.parentKey position {shape with columns := shape.columns ++ [column]} key =
      catalog.parentKey position shape key := by
  unfold Catalog.parentKey
  simp only [indexes]
  have rest : ∀ named : Bool, (if (key.columns.length == 1 && named) = true then some ParentKey.rowid else
      if key.referenced.isEmpty = true then
        (List.find? (fun x => x.fst) (catalog.parentIndexes position shape)).bind fun x =>
          if (x.snd.length == key.columns.length) = true then
            some (ParentKey.columns (key.columns.zip (List.map (fun x => x.fst) x.snd)))
          else none
      else Option.map ParentKey.columns
        (List.findSome? (fun x => matchIndex {shape with columns := shape.columns ++ [column]} key x.snd)
          (catalog.parentIndexes position shape))) =
      (if (key.columns.length == 1 && named) = true then some ParentKey.rowid else
      if key.referenced.isEmpty = true then
        (List.find? (fun x => x.fst) (catalog.parentIndexes position shape)).bind fun x =>
          if (x.snd.length == key.columns.length) = true then
            some (ParentKey.columns (key.columns.zip (List.map (fun x => x.fst) x.snd)))
          else none
      else Option.map ParentKey.columns
        (List.findSome? (fun x => matchIndex shape key x.snd) (catalog.parentIndexes position shape))) := by
    intro named
    have search : List.findSome? (fun x => matchIndex {shape with columns := shape.columns ++ [column]} key x.snd)
        (catalog.parentIndexes position shape) =
        List.findSome? (fun x => matchIndex shape key x.snd) (catalog.parentIndexes position shape) :=
      findSome?_option_congr _ _ _ fun entry member => matchIndex_appendColumn shape column key entry.2 (below.2 entry member)
    rw [search]
  cases found : shape.rowidAlias with
  | none => simpa [found] using rest false
  | some alias =>
    have same := List.getElem?_append_left (l₂ := [column]) (below.1 alias found)
    cases referenced : key.referenced with
    | nil => simp
    | cons name more =>
      cases more with
      | nil => simpa [found, referenced, same] using rest _
      | cons other more => simpa [found, referenced] using rest false

/-- For every catalog, target, column and foreign key: if the table at the target meets
{name}`CatalogTable.SelectionBelow`, the key selects the same parent link after
{name}`Catalog.addColumn`: the same table, or none, and the same parent key, or none. The new
column is the last column of its table and the name search is unchanged, so only a position
at or above the old width could change the selection. Proof sketch: the found table is the old one
with the column appended at the target ({name}`Catalog.findTable_addColumn`), and the view lookup is unchanged ({name}`Catalog.findView_addColumn`); the parent key is the
same by {name}`Catalog.parentKey_appendColumn`, or by {name}`Catalog.parentIndexes_addColumn` for
another position. -/
theorem Catalog.parentLink_addColumn (catalog : Catalog) (target : Nat) (column : CatalogColumn) (key : ForeignKey)
    (below : ∀ shape, catalog.tableAt target = some shape → shape.SelectionBelow catalog target) :
    (catalog.addColumn target column).parentLink key = catalog.parentLink key := by
  unfold Catalog.parentLink
  rw [Catalog.findTable_addColumn]
  cases found : catalog.findTable key.table with
  | none => simp [Catalog.findView_addColumn]
  | some pair =>
    obtain ⟨position, shape⟩ := pair
    obtain ⟨object, atPosition, entry, _⟩ := Catalog.findTable_some catalog _ _ _ found
    have present : catalog.tableAt position = some shape := by
      obtain ⟨_, objectEntry⟩ := object
      cases entry
      simp [Catalog.tableAt, atPosition]
    by_cases here : position = target
    · subst here
      simp only [Option.map_some, present, Option.isSome_some, and_self, ite_true]
      rw [Catalog.parentKey_appendColumn catalog (catalog.addColumn position column) position shape column key
        (by rw [Catalog.parentIndexes_addColumn, Catalog.parentIndexes_appendColumn catalog position shape column
          (below shape present).2]) (below shape present)]
    · simp only [Option.map_some, here, false_and, ite_false]
      unfold Catalog.parentKey
      simp only [Catalog.parentIndexes_addColumn]

end Belay.Sqlite.Model
