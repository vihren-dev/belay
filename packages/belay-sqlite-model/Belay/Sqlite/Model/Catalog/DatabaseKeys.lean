module

public import Belay.Sqlite.Model.Catalog.Database
import Belay.Sqlite.Model.Catalog.Catalog

public section

set_option doc.verso true

namespace Belay.Sqlite.Model

/-- The unique keys of the table at the position in the database's catalog
({name}`Catalog.uniqueKeys`), which every write to it keeps unique. -/
def Database.keys (database : Database) (target : Nat) (table : Table) : List UniqueKey :=
  database.catalog.uniqueKeys target table.shape

end Belay.Sqlite.Model
