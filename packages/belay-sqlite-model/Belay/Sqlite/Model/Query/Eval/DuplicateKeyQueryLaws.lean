module

import all Belay.Sqlite.Model.Query.Eval.QueryEval
public import Belay.Sqlite.Model.Expressions.Exec -- shake: keep

public section

set_option doc.verso true

/-! The duplicate-key query of ADR 0017, S4 and S6: {lit}`SELECT c FROM t [WHERE w] GROUP BY k HAVING count(*) > 1`. It
keeps the rows of the table for which {lit}`w` is true, groups them by the key {lit}`k` under a collation and keeps
the groups of more than one row, so it has a row exactly when two such rows have a key that is equal under the
collation. NULL keys are equal here, unlike in a {lit}`UNIQUE` index. The phase rules of ADR 0027 give its results;
the fixture {lit}`tests/surface/SelectDuplicateKeySupport.lean` applies them. -/

namespace Belay.Sqlite.Model.Resolved

/-- The rows that a {lit}`WHERE` condition keeps: those for which it is true, or all rows when there is no condition. -/
def keptRows (context : EvalContext) (filter : Option Expr) (rows : List (List Value)) : List (List Value) :=
  rows.filter fun row => filter.all fun condition => truthy (condition.eval context row)

/-- Without a {lit}`WHERE` condition, every row is kept. Proof sketch: the filter keeps a row when the condition is absent. -/
theorem keptRows_none (context : EvalContext) (rows : List (List Value)) : keptRows context none rows = rows :=
  List.filter_eq_self.2 (by simp)

end Belay.Sqlite.Model.Resolved
