module

import all Belay.Sqlite.Model.Query.Eval.QueryEval
public import Belay.Sqlite.Model.Expressions.Exec -- shake: keep

public section

set_option doc.verso true

/-! {lit}`Resolved.countMatching` counts the rows that pass a query's optional
filter. It belongs to query evaluation because it tests the predicate on the
same source rows that a table scan supplies (ADR 0027). -/

namespace Belay.Sqlite.Model

/-- The number of rows of a table for which a condition is true in a context, in scan order: all the rows when
there is no condition. For example, with the condition {lit}`x > 1` it counts the rows whose {lit}`x` is greater
than one; a row for which the condition is NULL is not counted. -/
def Resolved.countMatching (context : Resolved.EvalContext) (condition : Option Resolved.Expr) (table : Table) : Nat :=
  ((Resolved.sourceRows table).filter fun row => condition.all fun expression =>
    Resolved.truthy (expression.eval context row)).length

end Belay.Sqlite.Model
