module
public import Belay.Sqlite.Model.Resolution.Select.QueryExpressions

public import Belay.Sqlite.Model.Resolution.Write.StatementExpressions
import all Belay.Sqlite.Model.Resolution.Write.StatementExpressions

public section

set_option doc.verso true

/-! The expressions read by query statements. -/

namespace Belay.Sqlite.Model.Resolved

/-- A query statement lists the expressions of the outer query first, followed by
those of each subquery in order. With no subqueries only the outer list remains.
Proof sketch: unfold the query case of {name}`Statement.clockExpressions`. -/
theorem Statement.clockExpressions_query (query : Query) (subqueries : List Query) :
    (Statement.query query subqueries).clockExpressions =
      query.expressions ++ subqueries.flatMap Query.expressions := by
  rfl

/-- A stored value has no expression to evaluate. Proof sketch: use the value case. -/
theorem Cell.expression?_value (value : Value) : (Cell.value value).expression? = none := by rfl

end Belay.Sqlite.Model.Resolved
