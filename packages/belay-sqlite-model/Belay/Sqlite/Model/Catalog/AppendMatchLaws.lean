module

import all Belay.Sqlite.Model.Catalog.CatalogObjects
public import Belay.Sqlite.Model.Catalog.CatalogObjects

public section

set_option doc.verso true

/-! An appended match is the first match if the original lookup failed. -/

namespace Belay.Sqlite.Model

/-- For every test, list and item: if {name}`findPosition` finds nothing in the
list and the test accepts the item, it finds the item after the list. The proof
inducts over the list: the test rejects each head, so each step adds one to the
position, and the empty prefix finds the item at position zero. -/
theorem findPosition_append_none {test : α → Bool} {items : List α} (absent : findPosition test items = none)
    (accepted : test item = true) : findPosition test (items ++ [item]) = some (items.length, item) := by
  induction items with
  | nil => simp [findPosition, accepted]
  | cons head rest ih =>
    simp only [findPosition] at absent
    split at absent
    · cases absent
    · rename_i rejected
      have tail := ih (by simpa using absent)
      simp [findPosition, List.cons_append, rejected, tail]

end Belay.Sqlite.Model
