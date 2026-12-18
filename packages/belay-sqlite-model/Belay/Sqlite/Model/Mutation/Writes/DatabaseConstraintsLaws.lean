module

public import Belay.Sqlite.Model.Mutation.Writes.DatabaseConstraints

public section

set_option doc.verso true

namespace Belay.Sqlite.Model

/-- For every valid database, no two rows of a table share a rowid
({name}`Database.RowidsDistinct`). Proof sketch: take the rowid field of the admission proof. -/
theorem Database.Valid.rowid_unique {database : Database} (valid : database.Valid profile) :
    database.RowidsDistinct :=
  valid.admitted.rowidsDistinct

end Belay.Sqlite.Model
