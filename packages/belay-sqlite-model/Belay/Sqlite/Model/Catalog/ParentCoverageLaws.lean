module

public import Belay.Sqlite.Model.Catalog.CatalogData
public import Belay.Sqlite.Model.Catalog.DatabaseData
import Belay.Sqlite.Model.Values.Core.ValueLaws
import all Belay.Sqlite.Model.Catalog.CatalogData
import all Belay.Sqlite.Model.Catalog.DatabaseData

public section

set_option doc.verso true

/-! The origin of parent columns and rowid aliases selected by a foreign key. -/

namespace Belay.Sqlite.Model

/-- For every eligible index marked as the primary key, each column belongs to the
parent primary key. Proof sketch: only the synthesized primary index has this flag. -/
theorem Catalog.parentIndexes_primary_column {catalog : Catalog} {position : Nat} {parent : CatalogTable}
    {index : List (Nat × Collation)} (member : (true, index) ∈ catalog.parentIndexes position parent)
    {column : Nat × Collation} (inside : column ∈ index) : column.1 ∈ parent.primaryKey := by
  unfold Catalog.parentIndexes at member
  simp only [List.mem_append] at member
  rcases member with (primary | unique) | created
  · split at primary
    · simp at primary
    · simp only [List.mem_singleton, Prod.mk.injEq, true_and] at primary
      subst index
      obtain ⟨selected, selectedMember, equal⟩ := List.mem_map.mp inside
      subst column
      exact selectedMember
  · obtain ⟨key, _, equal⟩ := List.mem_map.mp unique
    cases equal
  · obtain ⟨object, _, selected⟩ := List.mem_filterMap.mp created
    cases kind : object.entry with
    | table table | view table => simp [kind] at selected
    | trigger trigger => simp [kind] at selected
    | index created =>
      simp only [kind] at selected
      split at selected
      · cases selected
      · obtain ⟨found, _, equal⟩ := Option.map_eq_some_iff.mp selected
        cases equal

/-- Each column pair in a catalog-selected key either comes from the primary
key of a declaration without parent names or belongs to an explicit index
mapping. Proof sketch: split the two branches of column key selection and
read the chosen pair from the zip or the successful index lookup. -/
theorem Catalog.parentKey_pair_source {catalog : Catalog} {position : Nat} {parent : CatalogTable}
    {key : ForeignKey} {pairs : List (Nat × Nat)}
    (found : catalog.parentKey position parent key = some (.columns pairs))
    {pair : Nat × Nat} (member : pair ∈ pairs) :
    (key.referenced.isEmpty = true ∧ pair.2 ∈ parent.primaryKey) ∨
      ∃ index, matchIndex parent key index = some pairs := by
  unfold Catalog.parentKey at found
  extract_lets aliasNamed indexes at found
  split at found
  · cases found
  · split at found
    · rename_i implicit
      cases chosen : indexes.find? (·.1) with
      | none => simp [chosen] at found
      | some item =>
        simp only [chosen, Option.bind_some] at found
        split at found
        · cases found
          have indexMember := List.mem_of_find?_eq_some chosen
          have primary := List.find?_some chosen
          have parentMember := (List.of_mem_zip member).2
          obtain ⟨column, columnMember, equal⟩ := List.mem_map.mp parentMember
          have declared : column.1 ∈ parent.primaryKey := by
            apply Catalog.parentIndexes_primary_column (catalog := catalog) (position := position) (parent := parent)
              (index := item.2) (column := column) _ columnMember
            have same : (true, item.2) = item := by cases item; simp_all
            simpa only [same] using indexMember
          exact .inl ⟨implicit, equal ▸ declared⟩
        · cases found
    · obtain ⟨selected, matched, equal⟩ := Option.map_eq_some_iff.mp found
      cases equal
      obtain ⟨index, _, matchFound⟩ := List.exists_of_findSome?_eq_some matched
      exact .inr ⟨index.2, matchFound⟩

/-- For every selected rowid parent key, the table has an alias and the declaration
either omits parent names or names that alias alone. Proof sketch: this is the rowid
branch of {name}`Catalog.parentKey`; index branches return column keys. -/
theorem Catalog.parentKey_rowid_named {catalog : Catalog} {position : Nat} {parent : CatalogTable} {key : ForeignKey}
    (found : catalog.parentKey position parent key = some .rowid) :
    (match parent.rowidAlias, key.referenced with
    | some _, [] => true
    | some alias, [name] => (parent.columns[alias]?).any (·.name.sameName name)
    | some _, _ :: _ :: _ | none, _ => false) = true := by
  unfold Catalog.parentKey at found
  extract_lets aliasNamed indexes at found
  split at found
  · rename_i chosen
    exact (Bool.and_eq_true_iff.mp chosen).2
  · split at found
    · cases selected : indexes.find? (·.1) with
      | none => simp [selected] at found
      | some item =>
        simp only [selected, Option.bind_some] at found
        split at found <;> cases found
    · obtain ⟨selected, _, equal⟩ := Option.map_eq_some_iff.mp found
      cases equal

/-! Changing items without changing their tests preserves the position of a match. -/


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

/-! The position of a match stays in bounds and survives appends. -/


/-- For every test, list and found position: if {name}`findPosition` finds the
position, it is below the list length. The proof inducts over the list: the
head gives position zero, and a later match adds one to a position that is below
the tail length. -/
theorem findPosition_lt {test : α → Bool} {items : List α} (found : findPosition test items = some (index, item)) :
    index < items.length := by
  induction items generalizing index with
  | nil => simp [findPosition] at found
  | cons head rest ih =>
    simp only [findPosition] at found
    split at found
    · cases found; simp
    · obtain ⟨⟨inner, value⟩, innerFound, equal⟩ := Option.map_eq_some_iff.mp found
      cases equal
      simpa using ih innerFound

/-- For every test, list, suffix and found position: appending a suffix keeps the
position that {name}`findPosition` finds in the list. The proof inducts over the
list: the search stops at the same item before it reaches the suffix. -/
theorem findPosition_append {test : α → Bool} {items : List α} (more : List α)
    (found : findPosition test items = some (index, item)) :
    findPosition test (items ++ more) = some (index, item) := by
  induction items generalizing index with
  | nil => simp [findPosition] at found
  | cons head rest ih =>
    simp only [findPosition, List.cons_append] at found ⊢
    split at found
    · simp_all
    · obtain ⟨⟨inner, value⟩, innerFound, equal⟩ := Option.map_eq_some_iff.mp found
      cases equal
      simp_all

/-- For every requested name, {name}`columnPosition` finds a column of the table.
An empty name list requires nothing; repeated names are allowed. Use this to
establish column presence before projection; row width is separate. -/
def Covers (table : Table) (names : List Identifier) : Prop :=
  ∀ name ∈ names, ∃ index, columnPosition table.shape.columns name = some index

/-- Each requested name has a position in the covered table.
Proof sketch: Apply coverage to the requested name and its membership proof. -/
theorem Covers.locate {table : Table} {names : List Identifier} (covered : Covers table names)
    {name : Identifier} (member : name ∈ names) :
    ∃ index, columnPosition table.shape.columns name = some index :=
  covered name member

end Belay.Sqlite.Model
