module

public import Belay.Sqlite.Model.Catalog.DatabaseFacts
public import Belay.Sqlite.Model.Catalog.Catalog
import all Belay.Sqlite.Model.Catalog.DatabaseFacts
import all Belay.Sqlite.Model.Catalog.Database
import Belay.Sqlite.Model.Values.Scalar.StoreValueLaws

public section

set_option doc.verso true

namespace Belay.Sqlite.Model

/-- For a stored row and an existing column, reading the cell with NULL as the fallback
gives a value unchanged by that column's affinity. A missing cell reads NULL.
Proof sketch: split on whether the cell exists and apply storedness when it does. -/
theorem Row.Stored.getD {row : Row} {columns : List CatalogColumn} (stored : row.Stored columns)
    {position : Nat} {column : CatalogColumn} (found : columns[position]? = some column) :
    Value.store column.affinity (row.values.getD position .null) = row.values.getD position .null := by
  rw [List.getD_eq_getElem?_getD]
  cases cell : row.values[position]? with
  | none => simp [Value.store_null]
  | some value => exact stored position column value found cell

/-- In any table with distinct rowids, two member rows with equal rowids are equal.
Proof sketch: their indices in the rowid list coincide because that list has no duplicates. -/
theorem Table.RowidsDistinct.row_eq {table : Table} (distinct : table.RowidsDistinct)
    {left right : Row} (first : left ∈ table.rows) (second : right ∈ table.rows)
    (same : left.rowid = right.rowid) : left = right := by
  obtain ⟨i, belowI, atI⟩ := List.mem_iff_getElem.mp first
  obtain ⟨j, belowJ, atJ⟩ := List.mem_iff_getElem.mp second
  have index : i = j := distinct.eq_of_getElem_eq (by simpa using belowI) (by simpa using belowJ) (by
    simp only [List.getElem_map]
    simpa only [atI, atJ] using same)
  subst j
  exact atI.symm.trans atJ

/-- For every database, position and row list, replacing the stored rows leaves
the catalog unchanged. Proof sketch: unfold the record update. -/
theorem Database.setRows_catalog (database : Database) (position : Nat) (rows : List Row) :
    (database.setRows position rows).catalog = database.catalog := by rfl

end Belay.Sqlite.Model
