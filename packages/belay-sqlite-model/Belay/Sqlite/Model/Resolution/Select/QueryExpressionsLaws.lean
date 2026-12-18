module
public import Belay.Sqlite.Model.Resolution.Select.AggregateQueries
import all Belay.Sqlite.Model.Resolution.Select.AggregateQueries

public import Belay.Sqlite.Model.Resolution.Select.QueryExpressions
import all Belay.Sqlite.Model.Resolution.Select.QueryExpressions

public import Belay.Sqlite.Model.Resolution.Select.SimpleQuery
import all Belay.Sqlite.Model.Resolution.Select.SimpleQuery

public section

set_option doc.verso true

/-! The expressions checked before running a query block. -/

namespace Belay.Sqlite.Model.Resolved

/-- For every query, {name}`Query.expressions` equals its filter as a list, followed by
the expressions of each source in order, followed by {name}`Query.keptExpressions`.
Proof sketch: unfold {name}`Query.expressions`. -/
theorem Query.expressions_eq (query : Query) :
    query.expressions =
      query.filter.toList ++ query.sources.flatMap QuerySource.expressions ++ query.keptExpressions := by
  rfl

/-- The expressions of {lit}`SELECT 1 WHERE c` are the condition and the literal 1. Proof sketch: the
definitions compute. -/
theorem Query.selectOneWhere_expressions (condition : Expr) :
    (Query.selectOneWhere condition).expressions = [condition, .literal (.integer 1)] := by rfl

/-- For each query, {name}`Query.keptExpressions` lists scalar columns, column
operands, aggregate operands, grouping expressions, order keys and the optional
HAVING expression, in that order. Proof sketch: unfold the concatenation. -/
theorem Query.keptExpressions_eq (query : Query) :
    query.keptExpressions =
    query.columns.flatMap Output.scalars ++ query.columns.flatMap Output.operands ++
      query.aggregates.flatMap (Output.aggregate · |>.operands) ++ query.groupBy.map Prod.fst ++
      query.orderBy.flatMap (·.key.expressions) ++ query.having.toList := by rfl

/-- Binding the limit and offset of any query preserves its expression list.
Proof sketch: both projections ignore the window fields. -/
theorem Query.expressions_window (q : Query) (limit : Option Nat) (offset : Nat) :
    ({ q with limit, offset, limitParameter := none, offsetParameter := none } : Query).expressions =
      q.expressions := by rfl

end Belay.Sqlite.Model.Resolved

namespace Belay.Sqlite.Model

/-- For every sources, condition and result name, the expressions of the count query are the condition, if
any, then the expressions of the sources ({name}`Resolved.QuerySource.expressions`): {lit}`count(*)` has no
operand. Proof sketch: the definitions compute. -/
theorem Resolved.Query.countOf_expressions (sources : List Resolved.QuerySource) (condition : Option Resolved.Expr)
    (name : String) :
    (Resolved.Query.countOf sources condition name).expressions =
      condition.toList ++ sources.flatMap Resolved.QuerySource.expressions := by
  simp [Resolved.Query.expressions, Resolved.Query.keptExpressions, Resolved.Query.countOf, Resolved.Output.scalars,
    Resolved.Output.operands]

end Belay.Sqlite.Model
