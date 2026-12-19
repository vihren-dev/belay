module

public import Belay.Sqlite.Model.Catalog.ForeignKeyMapping
import all Belay.Sqlite.Model.Catalog.ForeignKeyMapping

public section

set_option doc.verso true

namespace Belay.Sqlite.Model

/-- For every mapping, child position and foreign key, the link keeps the position
and key and uses the parent selected by the mapping. Proof sketch: unfold the link. -/
theorem ForeignKeyMapping.link_eq (mapping : ForeignKeyMapping) (child : Nat) (key : ForeignKey) :
    mapping.link child key = { child, key, parent := mapping.parent child key } := by rfl

/-- For every catalog, child position and foreign key, the catalog mapping selects
the parent given by {name}`Catalog.parentLink` for that key. Proof sketch: unfold the mapping. -/
theorem Catalog.foreignKeyMapping_parent (catalog : Catalog) (child : Nat) (key : ForeignKey) :
    catalog.foreignKeyMapping.parent child key = catalog.parentLink key := by rfl

end Belay.Sqlite.Model
