module

public import Belay.Sqlite.Model.Mutation.Writes.LiteralData
public import Belay.Sqlite.Model.Mutation.Writes.DatabaseConstraints
import all Belay.Sqlite.Model.Mutation.Writes.DatabaseConstraints
import Belay.Sqlite.Model.Catalog.TableChangesLaws
import Belay.Sqlite.Model.Catalog.UniqueKeyLaws
import Belay.Sqlite.Model.Catalog.DatabaseFactsLaws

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

end Belay.Sqlite.Model
