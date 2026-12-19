module

public import Belay.Sqlite.Model.Catalog.DropKeyLaws
public import Belay.Sqlite.Model.Mutation.Writes.LiteralDomain
import Belay.Sqlite.Model.Catalog.KeyReadLaws
import Belay.Sqlite.Model.Catalog.StoredCellLaws
import Belay.Sqlite.Model.Catalog.TableMutationLaws
import Belay.Sqlite.Model.Mutation.Writes.UniqueKeyLookupLaws
import all Belay.Sqlite.Model.Mutation.Writes.LiteralDomain

public section

set_option doc.verso true

namespace Belay.Sqlite.Model

/-- For every database whose row lists match its catalog and object: if the database satisfies
{name}`Database.KeysUnique`, and when the object is a unique index on a table its rows have no
two rows that conflict on its key, then the database with the object and an empty row list
appended satisfies {name}`Database.KeysUnique`. Proof sketch: a table with rows is a table of
the database ({name}`Database.table_append_cases`), and each of its keys is an old key or the
key of the new index ({name}`Catalog.mem_uniqueKeys_append`). -/
theorem Database.KeysUnique.append {database : Database} (unique : database.KeysUnique)
    (aligned : database.rows.length = database.catalog.length) (object : CatalogObject)
    (newKey : ∀ index table, object.entry = .index index → index.unique = true → database.table index.table = some table →
      table.rows.Pairwise fun first second => LiteralData.keyEqual index.uniqueKey first second = false) :
    ({ catalog := database.catalog ++ [object], rows := database.rows ++ [[]] } : Database).KeysUnique := by
  apply (Database.EveryTable_iff _ _).mpr
  intro position table present
  rcases Database.table_append_cases aligned object present with old | empty
  · intro key member
    rcases Catalog.mem_uniqueKeys_append member with kept | ⟨index, entry, on, isUnique, same⟩
    · exact (Database.EveryTable_iff _ _).mp unique position table old key kept
    · subst same on
      exact newKey index table entry isUnique old
  · intro key _
    rw [empty]
    exact List.Pairwise.nil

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
