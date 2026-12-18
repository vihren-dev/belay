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

end Belay.Sqlite.Model
