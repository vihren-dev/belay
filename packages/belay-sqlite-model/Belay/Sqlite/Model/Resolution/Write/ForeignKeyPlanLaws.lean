module

public import Belay.Sqlite.Model.Resolution.Write.ForeignKeyPlan
import all Belay.Sqlite.Model.Resolution.Write.ForeignKeyPlan
import Belay.Sqlite.Model.Catalog.MappingCoverageLaws

public section

set_option doc.verso true

/-! The columns a foreign key plan marks for rechecking. -/

namespace Belay.Sqlite.Model

/-- For every successful explicit index mapping and selected pair, a false
{name}`ForeignKey.parentChanged` check means that the selected parent position is unmarked.
Proof sketch: the matching declaration name would otherwise make the check true. -/
theorem matchIndex_parent_unchanged {parent : CatalogTable} {key : ForeignKey} {index : List (Nat × Collation)}
    {pairs : List (Nat × Nat)} (matched : matchIndex parent key index = some pairs) {pair : Nat × Nat}
    (member : pair ∈ pairs) {changed : List Nat} (unchanged : key.parentChanged parent changed = false) :
    pair.2 ∉ changed := by
  obtain ⟨column, definition, nonempty, named⟩ := matchIndex_parent_named matched member
  intro changedHere
  have ignored := List.any_eq_false.mp unchanged pair.2 changedHere
  simp only [definition, nonempty, Bool.false_eq_true, ite_false] at ignored
  exact ignored named

/-- If the planner skips a child key, none of its declared columns occurs in
the change list. Proof sketch: specialize the failed search to the column. -/
theorem ForeignKey.child_unchanged {key : ForeignKey} {changed : List Nat}
    (unchanged : key.childChanged changed = false) {position : Nat} (declared : position ∈ key.columns) :
    position ∉ changed := by
  simpa using List.any_eq_false.mp unchanged position declared

end Belay.Sqlite.Model
