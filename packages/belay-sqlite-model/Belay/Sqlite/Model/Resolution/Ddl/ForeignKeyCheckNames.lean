module

public import Belay.Sqlite.Model.Catalog.Exec -- shake: keep

public section

set_option doc.verso true

/-! The column names used when resolving {lit}`PRAGMA foreign_key_check`. -/

namespace Belay.Sqlite.Model

/-- The names of the columns of {lit}`PRAGMA foreign_key_check`. -/
def foreignKeyCheckNames : List String := ["table", "rowid", "parent", "fkid"]

end Belay.Sqlite.Model
