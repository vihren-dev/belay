module

import Belay.Sqlite.Model.Values.Scalar.StoreValueLaws

import all Belay.Sqlite.Model.Catalog.DatabaseFacts
import all Belay.Sqlite.Model.Catalog.StoredRows
public import Belay.Sqlite.Model.Catalog.Catalog
public import Belay.Sqlite.Model.Catalog.DatabaseFacts
public import Belay.Sqlite.Model.Catalog.StoredRows

public section

set_option doc.verso true

/-! The stored form of a row, tested by pairing columns with cells. -/
namespace Belay.Sqlite.Model

/-- For every column list and row: if {name}`LiteralData.storedForm` holds for every
column/cell pair of the zip, the row is {name}`Row.Stored` for the columns. Use this to
prove stored form of a concrete row by computation, or of an admitted inserted row.
Proof sketch: a position with both a column and a cell gives a pair of the zip. -/
theorem Row.Stored.of_storedForm {columns : List CatalogColumn} {row : Row}
    (all : (columns.zip row.values).all (fun (column, value) => LiteralData.storedForm column.affinity value) = true) :
    row.Stored columns := by
  intro position column value columnAt cellAt
  have pair : (columns.zip row.values)[position]? = some (column, value) := by
    simp [List.getElem?_zip_eq_some, columnAt, cellAt]
  have member := List.mem_of_getElem? pair
  have check := List.all_eq_true.mp all _ member
  simpa [LiteralData.storedForm] using check

/-- For every column list and row: if the row is {name}`Row.Stored` for the columns,
{name}`LiteralData.storedForm` holds for every column/cell pair of the zip. Proof
sketch: a pair of the zip has a position with that column and that cell. -/
theorem Row.Stored.storedForm {columns : List CatalogColumn} {row : Row} (stored : row.Stored columns) :
    (columns.zip row.values).all (fun (column, value) => LiteralData.storedForm column.affinity value) = true := by
  apply List.all_eq_true.mpr
  intro ⟨column, value⟩ member
  obtain ⟨position, pair⟩ := List.mem_iff_getElem?.mp member
  rw [List.getElem?_zip_eq_some] at pair
  simpa [LiteralData.storedForm] using stored position column value pair.1 pair.2

/-- Decide {name}`Row.Stored` by computing {name}`LiteralData.storedForm` over the zip of
columns and cells, so a concrete row's stored form can be proved with {lit}`decide`. -/
instance Row.decidableStored (columns : List CatalogColumn) (row : Row) : Decidable (row.Stored columns) :=
  decidable_of_iff _ ⟨Row.Stored.of_storedForm, Row.Stored.storedForm⟩


/-- A value passes the stored form test for an affinity exactly when applying
that affinity leaves the value unchanged. Proof sketch: Boolean equality on values
agrees with equality. -/
theorem LiteralData.storedForm_iff (affinity : Affinity) (value : Value) :
    storedForm affinity value = true ↔ Value.store affinity value = value := by
  simp only [storedForm, beq_iff_eq]

/-- For every storage affinity, the NULL cell is in the stored form of the affinity
({name}`LiteralData.storedForm`). Proof sketch: use the storage equation for NULL. -/
theorem storedForm_null (affinity : Affinity) : LiteralData.storedForm affinity .null = true := by
  exact (LiteralData.storedForm_iff _ _).mpr (Value.store_null _)

/-- For every row that is stored for the columns ({name}`Row.Stored`), column position and column at it: the cell of the
row at the position, or NULL when the row has no cell there, is in the stored form of the column's affinity
({name}`LiteralData.storedForm`). Proof sketch: a present cell is stored by the hypothesis; a missing cell is NULL
({name}`storedForm_null`). -/
theorem Row.Stored.storedForm_getD {columns : List CatalogColumn} {row : Row} (stored : row.Stored columns)
    {index : Nat} {column : CatalogColumn} (columnAt : columns[index]? = some column) :
    LiteralData.storedForm column.affinity (row.values.getD index .null) = true := by
  cases cellAt : row.values[index]? with
  | none => simp [List.getD_eq_getElem?_getD, cellAt, storedForm_null]
  | some cell =>
    simp only [List.getD_eq_getElem?_getD, cellAt, Option.getD_some, LiteralData.storedForm, beq_iff_eq]
    exact stored index column cell columnAt cellAt

end Belay.Sqlite.Model
