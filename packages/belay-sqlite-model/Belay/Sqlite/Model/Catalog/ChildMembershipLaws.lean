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

/-- For every list and position, child links are the matching links in reverse order.
Proof sketch: unfold the catalog selection. -/
theorem childLinks_eq (links : List ForeignKeyLink) (position : Nat) :
    childLinks links position = (links.filter (·.child == position)).reverse := by rfl

/-- For every list and position, parent selection reverses the links whose located or
mismatched parent has this position. Missing parents are skipped. Proof sketch: unfold the selection. -/
theorem parentLinks_eq (links : List ForeignKeyLink) (position : Nat) :
    parentLinks links position = (links.filter fun link => match link.parent with
      | .located parent _ | .mismatch parent => parent == position
      | .missing => false).reverse := by rfl

end Belay.Sqlite.Model
