module

import all Belay.Sqlite.Model.Expressions.BoundContextLaws
import all Belay.Sqlite.Model.Expressions.Comparison
import all Belay.Sqlite.Model.Expressions.EvalContextLaws
import all Belay.Sqlite.Model.Expressions.ExprEvalLaws
import all Belay.Sqlite.Model.Expressions.ExprFault
import all Belay.Sqlite.Model.Expressions.IntegerCompareLaws
import all Belay.Sqlite.Model.Expressions.UniqueLookupCompareLaws
public import Belay.Sqlite.Model.Expressions.BoundContextLaws
public import Belay.Sqlite.Model.Expressions.Comparison
public import Belay.Sqlite.Model.Expressions.EvalContextLaws
public import Belay.Sqlite.Model.Expressions.ExprEval
public import Belay.Sqlite.Model.Expressions.ExprFault

public section

set_option doc.verso true

/-! A count at most one as a SQL comparison. -/

namespace Belay.Sqlite.Model

/-- The result of a subquery that gives one row with the integer {lit}`count`, no fault and certain rows, as
{lit}`SELECT count(*) FROM t` does. -/
def Resolved.SubqueryRun.count (count : Nat) : Resolved.SubqueryRun :=
  { rows := [[.integer count]], fault := .none }

namespace Resolved

/-- For every parameters and number of rows: the condition {lit}`n <= 1`, with the subquery value {lit}`n`
({name}`Resolved.SubqueryRun.count`) in the context of the parameters, with no affinity, under the binary collation,
against the integer literal 1, is true ({name}`truthy`) exactly when the number
is at most one. Proof sketch: the comparison of two integers under any collation is the order of the integers
({name}`Collation.compare_integer`). -/
theorem truthy_count_le_one (parameters : List Value) (n : Nat) :
    truthy ((Expr.compare .le none (.subquery 0) (.literal (.integer 1)) .binary).eval
      ((EvalContext.bound parameters).withRuns [SubqueryRun.count n]) []) = decide (n ≤ 1) := by
  simp [Expr.eval_compare, Expr.eval_subquery, Expr.eval_literal, EvalContext.withRuns_subqueries, comparisonOperands,
    SubqueryRun.count, Value.isNull, Comparison.holds, Collation.compare_integer, truth, truthy, Comparison.apply]
  rcases Int.lt_trichotomy (n : Int) 1 with less | equal | greater
  · simp [Int.compare_eq_lt.2 less, show n ≤ 1 by omega]
  · simp [equal, show n ≤ 1 by omega]
  · simp [Int.compare_eq_gt.2 greater, show ¬ n ≤ 1 by omega]

end Resolved

end Belay.Sqlite.Model
