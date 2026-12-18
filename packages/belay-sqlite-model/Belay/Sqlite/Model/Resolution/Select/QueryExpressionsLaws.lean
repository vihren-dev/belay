module

import Belay.Sqlite.Model.Forms.QuerySourceLaws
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

/-- A simple query has the given sources, filter, columns and names, with no grouping,
ordering, window or distinct clause. Proof sketch: unfold {name}`Query.simple`. -/
theorem Query.simple_eq (sources : List QuerySource) (filter : Option Expr) (columns : List Output)
    (names : List String) :
    Query.simple sources filter columns names =
      { sources, filter, aggregate := false, groupBy := [], columns, names, orderBy := [], offset := 0,
        limit := none, limitParameter := none, offsetParameter := none, outer := 0, aggregates := [],
        having := none, distinct := none } := by rfl

/-- For every scalar output, its only scalar is the expression itself and there
are no aggregate operands. Proof sketch: both projections compute. -/
theorem Output.scalar_parts (term : Expr) :
    (Output.scalar term).scalars = [term] ∧ (Output.scalar term).operands = [] := by
  exact ⟨rfl, rfl⟩

/-- Every first table source has an empty expression list because it has no join condition.
Proof sketch: expand the first source and compute the list. -/
theorem QuerySource.first_expressions (position : Nat) :
    (QuerySource.first position).expressions = [] := by rw [QuerySource.first_eq]; rfl

/-- Every simple query lists its filter, source expressions, scalar expressions and
aggregate operands in that order. Proof sketch: expand the query and discard empty lists. -/
theorem Query.simple_expressions (sources : List QuerySource) (filter : Option Expr)
    (columns : List Output) (names : List String) :
    (Query.simple sources filter columns names).expressions =
      filter.toList ++ sources.flatMap QuerySource.expressions ++
        (columns.flatMap Output.scalars ++ columns.flatMap Output.operands) := by
  simp [Query.expressions, Query.keptExpressions, Query.simple]

/-- Every whole-table aggregate lists the optional filter, then the source expressions,
then the operands of the aggregate. Proof sketch: expand the sole result column. -/
theorem Query.aggregateOf_expressions (sources : List QuerySource) (filter : Option Expr)
    (aggregate : Aggregate) (name : String) :
    (Query.aggregateOf sources filter aggregate name).expressions =
      filter.toList ++ sources.flatMap QuerySource.expressions ++ (Output.aggregate aggregate).operands := by
  simp [Query.expressions, Query.keptExpressions, Query.aggregateOf, Output.scalars]

/-- A table drawn from the initial state with no join condition has no source
expressions, at every position. Proof sketch: compute the source expression list. -/
theorem QuerySource.initial_expressions (position : Nat) :
    ({ kind := .inner, source := .initialTable position, condition := none } : QuerySource).expressions = [] := by
  rfl

/-- Setting any outer width preserves the expression list of every query.
Proof sketch: the list ignores that field. -/
theorem Query.expressions_outer (query : Query) (outer : Nat) :
    ({ query with outer } : Query).expressions = query.expressions := by rfl

/-- A simple projection lists the optional filter, then the source expressions, then the
projected expressions in order. Proof sketch: each scalar contributes itself and no operands. -/
theorem Query.simple_scalar_expressions (sources : List QuerySource) (filter : Option Expr)
    (columns : List Expr) (names : List String) :
    (Query.simple sources filter (columns.map Output.scalar) names).expressions =
      filter.toList ++ sources.flatMap QuerySource.expressions ++ columns := by
  simp [Query.simple_expressions, List.flatMap_map, Output.scalar_parts]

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
