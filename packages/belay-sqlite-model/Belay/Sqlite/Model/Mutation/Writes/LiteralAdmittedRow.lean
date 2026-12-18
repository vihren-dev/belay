module

import Belay.Sqlite.Model.Mutation.Writes.LiteralData
public import Belay.Sqlite.Model.Query.Exec -- shake: keep

public section

set_option doc.verso true

/-! The test of a row that the row engine writes (ADR 0022, D3, slice 4, owner decision M of the
status file, finding 16). A row that fails the test is not written: the engine ends the statement as
not described. The test is one Boolean, and a lemma says that it holds exactly when the row has the
four facts that the Admitted atoms "rowids in range", "rows wide", "rows stored" and "rows aliased"
need of a row. -/

namespace Belay.Sqlite.Model
namespace LiteralData

/-- Whether a row that is written to a table with the catalog entry is admitted: its rowid is in the
signed 64-bit range ({name}`boundedInteger`), it has one cell for each column, each cell is in the
stored form of its column ({name}`storedForm`), and the cell of the rowid alias, when the entry has
one, is the integer rowid. -/
def rowAdmitted (shape : CatalogTable) (row : Row) : Bool :=
  boundedInteger row.rowid && row.values.length == shape.columns.length &&
    (shape.columns.zip row.values).all (fun (column, value) => storedForm column.affinity value) &&
    shape.rowidAlias.all fun position => row.values[position]? == some (.integer row.rowid)

end LiteralData
end Belay.Sqlite.Model
