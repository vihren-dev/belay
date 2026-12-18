module

public import Belay.Sqlite.Model.Mutation.Writes.LiteralAdmittedRow
import all Belay.Sqlite.Model.Mutation.Writes.LiteralAdmittedRow
import all Belay.Sqlite.Model.Mutation.Writes.LiteralData
import Belay.Sqlite.Model.Catalog.DatabaseFactsLaws
import Belay.Sqlite.Model.Values.Scalar.LiteralDataLaws

public section

set_option doc.verso true

namespace Belay.Sqlite.Model
namespace LiteralData

/-- For every entry and row, {name}`rowAdmitted` is {lean}`true` exactly when the rowid is valid
({name}`validRowid`), the row has as many cells as the entry has columns, the row is
{name}`Row.Stored` for the columns, and the row is {name}`Row.Aliased` for the alias of the
entry. Proof sketch: each conjunct of the check is the fact in Boolean form; the zipped pairs are
the positions that have both a column and a cell. -/
theorem rowAdmitted_iff (shape : CatalogTable) (row : Row) :
    rowAdmitted shape row = true ↔ validRowid row.rowid ∧ row.values.length = shape.columns.length ∧
      row.Stored shape.columns ∧ row.Aliased shape.rowidAlias := by
  have stored : ((shape.columns.zip row.values).all fun (column, value) => storedForm column.affinity value) = true ↔
      row.Stored shape.columns := by
    simp only [List.all_eq_true, Row.Stored_iff, storedForm, beq_iff_eq, List.mem_iff_getElem?, List.getElem?_zip_eq_some]
    constructor
    · intro all position column value found cell
      exact all (column, value) ⟨position, found, cell⟩
    · rintro every ⟨column, value⟩ ⟨position, found, cell⟩
      exact every position column value found cell
  have aliased : (shape.rowidAlias.all fun position => row.values[position]? == some (.integer row.rowid)) = true ↔
      row.Aliased shape.rowidAlias := by
    simp only [Row.Aliased_iff]
    cases shape.rowidAlias <;> simp
  simp only [rowAdmitted, Bool.and_eq_true, beq_iff_eq, stored, aliased, boundedInteger_iff, validRowid_iff]
  simp only [and_assoc]

end LiteralData
end Belay.Sqlite.Model
