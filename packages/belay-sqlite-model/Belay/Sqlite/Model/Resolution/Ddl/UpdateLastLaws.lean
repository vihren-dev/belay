module

import all Belay.Sqlite.Model.Resolution.Ddl.Definitions
public import Belay.Sqlite.Model.Resolution.Ddl.Definitions

public section

set_option doc.verso true

/-! Changing the last element preserves earlier lookups and unchanged projections. -/

namespace Belay.Sqlite.Model

/-- For every list, function and position with at least one element after it, {name}`updateLast` of the list with the function has at the position the element of the list. Proof sketch: induction over the list; only the last element changes.  -/
theorem getElem?_updateLast (items : List α) (change : α → α) {position : Nat} (inside : position + 1 < items.length) :
    (updateLast items change)[position]? = items[position]? := by
  induction items generalizing position with
  | nil => simp at inside
  | cons first rest ih =>
    cases rest with
    | nil => simp at inside
    | cons second more =>
      cases position with
      | zero => simp [updateLast]
      | succ place => simpa [updateLast] using ih (by simpa using inside)

/-- For every list, function that changes an element, and function on the elements whose value the change keeps, the values of the function on {name}`updateLast` of the list with the change are the values of the function on the list. Proof sketch: induction over the list; only the last element changes, and its value is kept.  -/
theorem map_updateLast (items : List α) (change : α → α) (value : α → β) (keeps : ∀ item, value (change item) = value item) :
    (updateLast items change).map value = items.map value := by
  induction items with
  | nil => rfl
  | cons first rest ih =>
    cases rest with
    | nil => simp [updateLast, keeps]
    | cons second more => simpa [updateLast] using ih

end Belay.Sqlite.Model
