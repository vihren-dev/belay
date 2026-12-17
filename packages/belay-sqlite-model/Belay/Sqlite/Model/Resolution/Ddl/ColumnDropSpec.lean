module

public import Belay.Sqlite.Model.Catalog.Exec -- shake: keep
public import Belay.Sqlite.Model.Forms.Exec -- shake: keep

public section

set_option doc.verso true

/-! The CHECK constraints that remain after a column drop. -/

namespace Belay.Sqlite.Model

/-- The CHECK constraints of the table that stay when the column at the index is dropped: those of the
other columns in column order, then those of the table constraints. -/
def CatalogTable.checksAfterDrop (index : Nat) (table : CatalogTable) : List CheckConstraint :=
  (table.columns.eraseIdx index).flatMap (·.checks) ++ table.checks

end Belay.Sqlite.Model
