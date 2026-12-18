module

public import Belay.Sqlite.Model.Catalog.ParentKeyLookup
import all Belay.Sqlite.Model.Catalog.ParentKeyLookup

public section

set_option doc.verso true

namespace Belay.Sqlite.Model

/-- For every list of links and child position, a link is selected exactly when
it belongs to the list and names that child. Proof sketch: reversal preserves
membership and the filter tests the child's position. -/
theorem mem_childLinks_iff (links : List ForeignKeyLink) (position : Nat) (link : ForeignKeyLink) :
    link ∈ childLinks links position ↔ link ∈ links ∧ link.child = position := by
  simp [childLinks]

end Belay.Sqlite.Model
