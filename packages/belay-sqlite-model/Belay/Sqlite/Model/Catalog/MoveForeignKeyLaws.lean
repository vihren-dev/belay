module

public import Belay.Sqlite.Model.Catalog.ForeignKeyMapping
public import Belay.Sqlite.Model.Catalog.ParentMapLaws
import all Belay.Sqlite.Model.Catalog.ForeignKeyMapping
import all Belay.Sqlite.Model.Catalog.ParentMapLaws

public section

set_option doc.verso true

namespace Belay.Sqlite.Model

/-- For every key: the key with its child columns mapped by the identity is the key. Proof sketch: unfolding the
mapping leaves the identity map over the child columns. -/
@[simp] theorem ForeignKey.mapColumns_id (key : ForeignKey) : key.mapColumns id = key := by
  simp [ForeignKey.mapColumns]

/-- For every link and function: moving the child positions of a parent link keeps whether it is located. Proof
sketch: each constructor of the link keeps its own classification when the positions move. -/
@[simp] theorem ParentLink.isLocated_mapChildren (link : ParentLink) (move : Nat → Nat) :
    (link.mapChildren move).isLocated = link.isLocated := by
  cases link <;> rfl

/-- A located parent cannot be a mismatch for any name.
Proof sketch: A located parent and a mismatch have different constructors. -/
theorem ParentLink.ne_mismatch_of_located {parent : ParentLink}
    (located : parent.isLocated = true) (name) : parent ≠ .mismatch name := by
  rintro rfl
  contradiction

end Belay.Sqlite.Model
