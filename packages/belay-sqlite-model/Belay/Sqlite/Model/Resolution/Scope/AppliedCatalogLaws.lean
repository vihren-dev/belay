module

public import Belay.Sqlite.Model.Catalog.Database
public import Belay.Sqlite.Model.Resolution.Scope.StatementCatalog

public section

set_option doc.verso true

namespace Belay.Sqlite.Model

/-- The condition of "catalog supported" for a statement on a database and limits: the catalog after the
statement ({name}`Resolved.Statement.applyCatalog`) is valid under the limits. Statements that
leave the catalog unchanged require validity of the input catalog. -/
abbrev Resolved.Statement.AppliedValid (limits : Limits) (statement : Resolved.Statement) (database : Database) : Prop :=
  (statement.applyCatalog database.catalog).Valid limits

end Belay.Sqlite.Model
