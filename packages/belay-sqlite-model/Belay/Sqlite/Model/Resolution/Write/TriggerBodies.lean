module

import Belay.Sqlite.Model.Resolution.Select.QueryExpressions
public import Belay.Sqlite.Model.Forms.Exec -- shake: keep
public import Belay.Sqlite.Model.Values.Exec -- shake: keep

public section

set_option doc.verso true

/-! A raising SELECT must have a single unambiguous evaluation order. -/

namespace Belay.Sqlite.Model

/-- Whether a query of a raising SELECT is one that the model evaluates: no source, no
aggregate, no grouping, order, window, {lit}`HAVING` or {lit}`DISTINCT`, no subquery and no call
that can fail, so its one row raises in a known order. -/
def raiseQueryPlain (query : Resolved.Query) (subqueries : List Resolved.Query) : Bool :=
  query.sources.isEmpty && !query.aggregate && query.groupBy.isEmpty && query.orderBy.isEmpty && query.limit.isNone &&
    query.offset == 0 && query.having.isNone && query.distinct.isNone && subqueries.isEmpty &&
    !query.expressions.any (·.any Resolved.Expr.isFallibleCall)

end Belay.Sqlite.Model
