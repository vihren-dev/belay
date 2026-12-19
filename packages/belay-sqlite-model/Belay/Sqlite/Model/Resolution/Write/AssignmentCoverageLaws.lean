module

public import Belay.Sqlite.Model.Resolution.Write.ForeignKeyPlan
import all Belay.Sqlite.Model.Resolution.Write.ForeignKeyPlan

public section

set_option doc.verso true

/-! Coverage of explicit assignments by the UPDATE plan. -/

namespace Belay.Sqlite.Model

/-- For every shape and assigned list, each assigned position remains in the generated
column dependency closure. Proof sketch: both folds only retain or append positions. -/
theorem CatalogTable.assigned_mem_changedColumns (shape : CatalogTable) (assigned : List Nat) :
    ∀ position ∈ assigned, position ∈ shape.changedColumns assigned := by
  unfold CatalogTable.changedColumns
  apply List.foldlRecOn (motive := fun changed => ∀ position ∈ assigned, position ∈ changed)
  · intro position member
    exact member
  · intro changed before _ _
    apply List.foldlRecOn (motive := fun changed => ∀ position ∈ assigned, position ∈ changed) _ _ before
    intro reached before item _
    repeat' (first | split | dsimp only)
    all_goals first
      | exact before
      | (intro position member; exact List.mem_append_left _ (before position member))

end Belay.Sqlite.Model
