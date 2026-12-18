module

public import Belay.Sqlite.Model.Forms.Exec -- shake: keep

public section

set_option doc.verso true

/-! Resolution inspects the expressions of a query before evaluation chooses rows. -/

namespace Belay.Sqlite.Model.Resolved

/-- The scalar result columns of a query. -/
def Output.scalars : Output → List Expr
  | .scalar term => [term]
  | .aggregate _ => []

/-- The expressions that an aggregate result column evaluates over each row; none for a
scalar or {lit}`COUNT(*)`. A value of {lit}`json_group_array` or {lit}`json_group_object` is
written as {lit}`json_array` writes it, so it is the call {lit}`json_array(value)`, whose fault
is that of writing the value (a BLOB is JSONB, which the model does not describe). -/
def Output.operands : Output → List Expr
  | .scalar _ | .aggregate .countRows => []
  | .aggregate (.count operand) | .aggregate (.min operand _) | .aggregate (.max operand _)
  | .aggregate (.sum operand) | .aggregate (.avg operand) => [operand]
  | .aggregate (.jsonGroupArray operand _) => [.json .array (.cons operand .nil)]
  | .aggregate (.jsonGroupObject label value _) => [label, .json .array (.cons value .nil)]
  | .aggregate (.groupConcat operand separator) => operand :: separator.toList
  | .aggregate (.total operand) => [operand]

/-- The expressions of an {lit}`ORDER BY` key: an expression, or none for a result
column, which the result columns already cover. -/
def SortKey.expressions : SortKey → List Expr
  | .expression term => [term]
  | .output _ => []

/-- The expressions that a query evaluates over each row that passes {lit}`WHERE`: the
result columns, the aggregate operands, also of the aggregates that its expressions name, the
{lit}`GROUP BY` and {lit}`ORDER BY` keys, and {lit}`HAVING`. -/
def Query.keptExpressions (query : Query) : List Expr :=
  query.columns.flatMap Output.scalars ++ query.columns.flatMap Output.operands ++
    query.aggregates.flatMap (Output.aggregate · |>.operands) ++ query.groupBy.map Prod.fst ++
    query.orderBy.flatMap (·.key.expressions) ++ query.having.toList

/-- The expressions of a source of {lit}`FROM`: the arguments of a {lit}`json_each` source,
and the {lit}`ON` condition. -/
def QuerySource.expressions (join : QuerySource) : List Expr :=
  (match join.source with
    | .each json path => json :: path.toList
    | .table _ | .initialTable _ | .subquery .. | .pragma _ => []) ++ join.condition.toList

/-- Every expression of a query: {lit}`WHERE`, the expressions of its sources
({name}`QuerySource.expressions`) and {name}`Query.keptExpressions`. -/
def Query.expressions (query : Query) : List Expr :=
  query.filter.toList ++ query.sources.flatMap QuerySource.expressions ++ query.keptExpressions

end Belay.Sqlite.Model.Resolved
