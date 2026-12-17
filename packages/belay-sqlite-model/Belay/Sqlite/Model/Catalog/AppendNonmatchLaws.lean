module

import all Belay.Sqlite.Model.Catalog.CatalogObjects
public import Belay.Sqlite.Model.Catalog.CatalogObjects

public section

set_option doc.verso true

/-! Appending an item that fails the test preserves the result of a lookup. -/

namespace Belay.Sqlite.Model

/-- For every test, list and appended item that the test rejects: the search over the longer
list finds what the search over the list finds. Proof sketch: induction on the list.
The appended item fails the test in the empty case. A matching head ends both searches.
Otherwise the induction hypothesis applies to the tail. -/
theorem findPosition_append_single_rejected {α : Type} {test : α → Bool} (items : List α) {item : α}
    (rejected : test item = false) :
    findPosition test (items ++ [item]) = findPosition test items := by
  induction items with
  | nil => simp [findPosition, rejected]
  | cons head rest ih =>
    by_cases hit : test head = true
    · simp [findPosition, hit]
    · simp only [List.cons_append, findPosition, hit, Bool.false_eq_true, ↓reduceIte, ih]

end Belay.Sqlite.Model
