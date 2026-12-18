module

import Belay.Sqlite.Model.Catalog.LookupFailureLaws
import Belay.Sqlite.Model.Catalog.AppendMatchLaws

import Belay.Sqlite.Model.Catalog.LookupBoundsLaws
import all Belay.Sqlite.Model.Catalog.CatalogObjects
public import Belay.Sqlite.Model.Catalog.CatalogObjects

public section

set_option doc.verso true

/-! Adding columns after a match preserves the position of the column. -/

namespace Belay.Sqlite.Model

/-- For every column list, name, position and appended columns: if the name is found at the position in
the column list, it is found there after the columns are appended. In plain words, the first matching old
column still precedes the appended columns. Proof sketch: recover the successful search and apply its
append law ({name}`findPosition_append`). -/
theorem columnPosition_append {columns : List CatalogColumn} {name : Identifier} {position : Nat}
    (found : columnPosition columns name = some position) (extra : List CatalogColumn) :
    columnPosition (columns ++ extra) name = some position := by
  obtain ⟨pair, located, equal⟩ := Option.map_eq_some_iff.mp found
  simp only [columnPosition, findPosition_append extra located, Option.map_some, equal]

/-- For every column list, name and appended column: if no old column has the name and the appended
column has it ({name}`Identifier.sameName`), the name is found at the old width after the column is
appended. Proof sketch: the absent prefix and the matching final name satisfy the first-match search
({name}`findPosition_append_none`). -/
theorem columnPosition_append_new {columns : List CatalogColumn} {name : Identifier} {column : CatalogColumn}
    (fresh : columnPosition columns name = none) (named : column.name.sameName name = true) :
    columnPosition (columns ++ [column]) name = some columns.length := by
  have absent : findPosition (fun column => column.name.sameName name) columns = none := by
    simpa only [columnPosition, Option.map_eq_none_iff] using fresh
  simp [columnPosition, findPosition_append_none (item := column) absent named]

/-- If a column name is absent, every existing column fails its name test.
Proof sketch: Remove the optional projection and use the failed position search to rule out each match. -/
theorem columnPosition_absent {columns : List CatalogColumn} {name : Identifier}
    (fresh : (columnPosition columns name).isNone = true) :
    ∀ column ∈ columns, column.name.sameName name = false :=
  (findPosition_eq_none_iff _ _).mp (Option.map_eq_none_iff.mp (Option.isNone_iff_eq_none.mp fresh))

end Belay.Sqlite.Model
