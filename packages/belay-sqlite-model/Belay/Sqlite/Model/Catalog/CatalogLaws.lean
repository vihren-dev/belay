module

public import Belay.Sqlite.Model.Catalog.Catalog
import all Belay.Sqlite.Model.Catalog.Catalog
import all Belay.Sqlite.Model.Catalog.CatalogObjects

public section

set_option doc.verso true

/-! Proofs about lookup in the catalog namespace for clients reasoning about schema changes. -/

namespace Belay.Sqlite.Model

/-- A name that finds a physical table cannot also find a view. Proof sketch:
both lookups read the same first object in their shared namespace. -/
theorem Catalog.findView_none_of_table {catalog : Catalog} {name : Identifier}
    {position : Nat} {table : CatalogTable} (found : catalog.findTable name = some (position, table)) :
    catalog.findView name = none := by
  unfold Catalog.findTable at found
  unfold Catalog.findView
  split at found <;> simp_all

/-- Column checks precede table checks and keep column order.
Proof sketch: expand the catalog's list of checks. -/
theorem CatalogTable.allChecks_eq (table : CatalogTable) :
    table.allChecks = table.columns.flatMap (·.checks) ++ table.checks := by rfl

end Belay.Sqlite.Model
