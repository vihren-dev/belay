module

public import Belay.Sqlite.Model.Catalog.DropKeyLaws
public import Belay.Sqlite.Model.Mutation.Writes.DatabaseConstraints
import all Belay.Sqlite.Model.Mutation.Writes.DatabaseConstraints
import Belay.Sqlite.Model.Mutation.Writes.KeysUniqueFrameLaws
import Belay.Sqlite.Model.Catalog.DatabaseFactsLaws

public section

set_option doc.verso true

namespace Belay.Sqlite.Model

/-- DROP preserves key uniqueness when each retained unique index keeps its table.
Proof sketch: every surviving table has its old rows and every surviving key was
already a key there by {name}`Catalog.DropCondition.key_kept`. Apply the frame law. -/
theorem Database.KeysUnique.drop {database : Database} (unique : database.KeysUnique) {positions : List Nat}
    (condition : database.catalog.DropCondition positions) : (database.drop positions).KeysUnique := by
  apply (Database.EveryTable_iff _ _).mpr
  intro position table present
  obtain ⟨old, kept, moved, found⟩ := Database.table_drop_cases present
  subst moved
  refine unique.frame found rfl fun key member => ?_
  exact condition.key_kept kept table.shape member

end Belay.Sqlite.Model
