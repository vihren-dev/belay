module

import Belay.Sqlite.Model.Resolution.Ddl.SyntaxSchema
import Belay.Sqlite.Model.Resolution.Select.SelectResolution
public import Belay.Sqlite.Model.Catalog.Exec -- shake: keep
public import Belay.Sqlite.Model.Forms.Exec -- shake: keep
public import Belay.Sqlite.Model.Resolution.Scope.Context

public section

set_option doc.verso true

/-! Query preparation can resolve source names against the initial database. -/

namespace Belay.Sqlite.Model

/-- Whether the query or one of its subqueries, which hold every derived table, expression subquery, common
table and compound term of the statement, has a source with a schema name. Only such a query needs the
initial database. A schema name in a column, as in {lit}`before.t.a`, needs a source with that schema name,
so it does not change the result. -/
def usesSchema (query : Syntax.Subquery) (subqueries : List Syntax.Subquery) : Bool :=
  (query :: subqueries).any Syntax.Subquery.hasSchemaSource

/-- Resolve a query against the catalog of the initial database and the catalog of the current database.
A query with no source that has a schema name resolves as {name}`resolveSelect` does without an initial
catalog, so that the initial catalog cannot change it ({lit}`resolveTwoState_ordinary`); a query with such a
source resolves its sources of {lit}`before` in the initial catalog and all others in the current catalog.
A schema name other than {lit}`before` is the restriction {name}`RestrictionKind.initialDatabase`. -/
def resolveTwoState (context : ResolveContext) (initial current : Catalog) (query : Syntax.Subquery)
    (subqueries : List Syntax.Subquery) : StatementResolution :=
  if usesSchema query subqueries then resolveSelect context current query subqueries (some initial)
  else resolveSelect context current query subqueries

end Belay.Sqlite.Model
