module

public import Belay.Sqlite.Model.Resolution.Select.CorrelatedQueryLaws

import Belay.Sqlite.Model.Resolution.Select.QueryAssemblyLaws
import all Belay.Sqlite.Model.Query.Eval.SelectSubqueryRulesLaws
public import Belay.Sqlite.Model.Expressions.Exec -- shake: keep
public import Belay.Sqlite.Model.Resolution.Exec -- shake: keep

public section

set_option doc.verso true

/-! Filtering rows and projecting a single table with outer bindings. -/

namespace Belay.Sqlite.Model.Resolved

/-- Whether an optional {lit}`WHERE` expression keeps a row in a context: there is no expression, or the expression is
true for the row. It is the test of {name}`filtered`. -/
def conditionKeeps (condition : Option Expr) (context : EvalContext) (row : List Value) : Bool :=
  condition.all fun expression => truthy (expression.eval context row)

/-- An absent condition keeps every row. A present one keeps precisely the rows
where its result is true in SQL.
Proof sketch: Expand the condition test and its default for a missing condition. -/
theorem conditionKeeps_eq (condition : Option Expr) (context : EvalContext) (row : List Value) :
    conditionKeeps condition context row =
      condition.all fun expression => truthy (expression.eval context row) := by rfl


/-- The expressions of the query {name}`Query.oneTable` are its condition and its result expressions. Proof sketch:
unfold the expressions of the query; the one source has no condition and no argument. -/
theorem Query.oneTable_expressions (table outer : Nat) (condition : Option Expr) (projections : List Expr)
    (names : List String) :
    (Query.oneTable table outer condition projections names).expressions = condition.toList ++ projections := by
  simp [Query.oneTable_eq, Query.expressions_outer, Query.simple_scalar_expressions, QuerySource.first_expressions]

end Belay.Sqlite.Model.Resolved
