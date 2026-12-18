module

public import Belay.Sqlite.Model.Catalog.Catalog
public import Belay.Sqlite.Model.Catalog.Keys
import all Belay.Sqlite.Model.Catalog.Catalog
import all Belay.Sqlite.Model.Catalog.Keys

public section

set_option doc.verso true

namespace Belay.Sqlite.Model

/-- Each index supplies its terms and filter to its unique key.
Proof sketch: unfold {name}`CatalogIndex.uniqueKey`. -/
theorem CatalogIndex.uniqueKey_eq (index : CatalogIndex) :
    index.uniqueKey =
      { terms := index.keys, filter := index.filter } := by rfl

/-- For each column list and list of positions, the unfiltered key uses the collation
of each selected column and defaults to BINARY for absent columns.
Proof sketch: unfold {name}`UniqueKey.ofColumns`. -/
theorem UniqueKey.ofColumns_eq (columns : List CatalogColumn) (positions : List Nat) :
    UniqueKey.ofColumns columns positions =
      { terms := positions.map fun position =>
          { term := .column position, collation := (columns[position]?.map (·.collation)).getD .binary } } := by rfl

/-- For each catalog, position and table, the declared keys come first, followed by
the unique indexes at that position in catalog order.
Proof sketch: unfold {name}`Catalog.uniqueKeys`. -/
theorem Catalog.uniqueKeys_eq (catalog : Catalog) (position : Nat) (table : CatalogTable) :
    catalog.uniqueKeys position table =
      ((if table.primaryKey.isEmpty then [] else [table.primaryKey]) ++ table.uniqueKeys).map
          (UniqueKey.ofColumns table.columns) ++
        catalog.filterMap fun object => match object.entry with
          | .index index => if index.table == position && index.unique then some index.uniqueKey else none
          | .table _ | .view _ | .trigger _ => none := by rfl

/-- For every catalog, position, table and list of column positions: if the list is a {lit}`UNIQUE` constraint of the
table ({name}`CatalogTable.uniqueKeys`), the key of these columns under their collations ({name}`UniqueKey.ofColumns`)
is a unique key of the table ({name}`Catalog.uniqueKeys`). Proof sketch: the keys of the table list the keys of its
constraints first. -/
theorem Catalog.ofColumns_mem_uniqueKeys_of_unique (catalog : Catalog) (position : Nat) (table : CatalogTable)
    {columns : List Nat} (declared : columns ∈ table.uniqueKeys) :
    UniqueKey.ofColumns table.columns columns ∈ catalog.uniqueKeys position table :=
  List.mem_append_left _ (List.mem_map_of_mem (List.mem_append_right _ declared))

/-- For every catalog, position and table with a {lit}`PRIMARY KEY`: the key of the columns of the primary key under their
collations ({name}`UniqueKey.ofColumns`) is a unique key of the table ({name}`Catalog.uniqueKeys`). Proof sketch: the
keys of the table list its primary key first. -/
theorem Catalog.ofColumns_mem_uniqueKeys_of_primaryKey (catalog : Catalog) (position : Nat) (table : CatalogTable)
    (declared : table.primaryKey.isEmpty = false) :
    UniqueKey.ofColumns table.columns table.primaryKey ∈ catalog.uniqueKeys position table := by
  refine List.mem_append_left _ (List.mem_map_of_mem (List.mem_append_left _ ?_))
  simp [declared]

/-- For every catalog, position, catalog table and index of the catalog that is on the position and is
unique: the key of the index is one of the unique keys of the table at the position
({name}`Catalog.uniqueKeys`). Proof sketch: the unique indexes of the catalog on the position are the last part of
the list, and the index is one of them. -/
theorem CatalogIndex.uniqueKey_mem_uniqueKeys {catalog : Catalog} {name : Identifier} {index : CatalogIndex}
    (indexed : ({ name, entry := .index index } : CatalogObject) ∈ catalog) (position : Nat) (table : CatalogTable)
    (indexTable : index.table = position) (indexUnique : index.unique = true) :
    index.uniqueKey ∈ catalog.uniqueKeys position table :=
  List.mem_append_right _ (List.mem_filterMap.2 ⟨_, indexed, by simp [indexTable, indexUnique]⟩)

/-- For every catalog, object, position, table entry and key: if the key is a unique key of the
position in the catalog with the object appended ({name}`Catalog.uniqueKeys`), it is a unique
key of the position in the catalog, or the object is a unique index on the position and the key
is its key ({name}`CatalogIndex.uniqueKey`). Proof sketch: the keys of the appended catalog are
the old keys followed by the key of the object, which is present only for a unique index on the
position. -/
theorem Catalog.mem_uniqueKeys_append {catalog : Catalog} {object : CatalogObject} {position : Nat}
    {shape : CatalogTable} {key : UniqueKey} (member : key ∈ (catalog ++ [object]).uniqueKeys position shape) :
    key ∈ catalog.uniqueKeys position shape ∨ ∃ index, object.entry = .index index ∧ index.table = position ∧
      index.unique = true ∧ key = index.uniqueKey := by
  unfold Catalog.uniqueKeys at member ⊢
  rw [List.filterMap_append, ← List.append_assoc, List.mem_append] at member
  rcases member with old | new
  · exact .inl old
  · refine .inr ?_
    simp only [List.filterMap_cons, List.filterMap_nil] at new
    cases entry : object.entry with
    | table _ | view _ | trigger _ => simp [entry] at new
    | index index =>
      simp only [entry] at new
      by_cases on : index.table = position ∧ index.unique = true
      · simp only [on, beq_self_eq_true, Bool.and_self, ↓reduceIte, List.mem_singleton] at new
        exact ⟨index, rfl, on.1, on.2, new⟩
      · have off : (index.table == position && index.unique) = false := by
          simpa [Bool.and_eq_true, beq_iff_eq] using on
        simp [off] at new

/-- For every catalog, position and table whose primary key is not empty: the primary key is in
{name}`Catalog.uniqueKeys` of the table.
Proof sketch: {name}`Catalog.uniqueKeys` starts with a primary key that is not empty. -/
theorem Catalog.primary_mem_uniqueKeys (catalog : Catalog) (position : Nat) {table : CatalogTable}
    (nonempty : table.primaryKey ≠ []) :
    UniqueKey.ofColumns table.columns table.primaryKey ∈ catalog.uniqueKeys position table := by
  unfold Catalog.uniqueKeys
  cases primary : table.primaryKey with
  | nil => exact absurd primary nonempty
  | cons _ _ => simp

end Belay.Sqlite.Model
