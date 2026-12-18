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

end Belay.Sqlite.Model
