module

import Belay.Sqlite.Model.Resolution.Ddl.PragmaResolution
import Belay.Sqlite.Model.Resolution.Ddl.ViewTableInfo
public import Belay.Sqlite.Model.Catalog.Exec -- shake: keep
public import Belay.Sqlite.Model.Forms.Exec -- shake: keep
public import Belay.Sqlite.Model.Resolution.Scope.Context
public import Belay.Sqlite.Model.Resolution.Scope.ResolveState
public import Belay.Sqlite.Model.Resolution.Scope.Resolved
public import Belay.Sqlite.Model.Values.Exec -- shake: keep

public section

set_option doc.verso true

/-! {lit}`PRAGMA table_info` of a view (ADR 0019, D5). SQLite reads the view's current columns
the way a query reads them, so the pragma reuses the select resolver: the rows describe the
columns of {lit}`SELECT * FROM view`. A view that SQLite cannot read gives the prepare error of
that query. -/

namespace Belay.Sqlite.Model

/-- Resolve a pragma statement: {lit}`PRAGMA table_info` of a view is {name}`resolveViewTableInfo`,
and every other pragma is {name}`resolvePragma`. -/
def resolveStatementPragma (context : ResolveContext) (state : ResolveState) :
    Syntax.Pragma → Except NodeRestriction (Resolved.Statement × ResolveState)
  | .tableInfo table =>
    if (state.catalog.findView table).isSome then resolveViewTableInfo context state table
    else resolvePragma state (.tableInfo table)
  | .setting setting value => resolvePragma state (.setting setting value)
  | .foreignKeyList table => resolvePragma state (.foreignKeyList table)
  | .check quick limit table => resolvePragma state (.check quick limit table)
  | .foreignKeyCheck table => resolvePragma state (.foreignKeyCheck table)

end Belay.Sqlite.Model
