module

import all Belay.Sqlite.Model.Expressions.Comparison
import all Belay.Sqlite.Model.Expressions.DerivedColumnTableLaws
import all Belay.Sqlite.Model.Expressions.ExprCongruenceLaws
import all Belay.Sqlite.Model.Expressions.ExprEval
import all Belay.Sqlite.Model.Expressions.ExprFault
import all Belay.Sqlite.Model.Expressions.Truth
public import Belay.Sqlite.Model.Expressions.DerivedColumnTableLaws

public section

set_option doc.verso true

/-! A row-only expression has the same value in every context.
The kernel can evaluate the syntactic test with {lit}`decide +kernel`. -/

namespace Belay.Sqlite.Model.Resolved

/-- Whether a node of a resolved expression reads anything other than its row: the clock, a counter, an
aggregate value, a subquery or a parameter ({name}`Expr.readsBeyondRowAndParameters`, or a parameter).
Other nodes return false; {name}`Expr.any` checks their operands. For example, the column node of
{lit}`lower(email)` returns false, and the node of {lit}`?1` returns true. -/
def Expr.readsBeyondRow (node : Expr) : Bool :=
  node.readsBeyondRowAndParameters || node matches .parameter _

/-- For every resolved expression with no node that {name}`Expr.readsBeyondRow` finds, the expression is
context-free ({name}`Expr.ContextFree`): every two evaluation contexts give it the same value on every row.
Proof sketch: {name}`Expr.evaluate_congr` with the nodes of {name}`Expr.readsBeyondRow` masked; every node
that remains reads only the row. -/
theorem Expr.contextFree_of_rowOnly {expression : Expr} (rowOnly : expression.any Expr.readsBeyondRow = false) :
    expression.ContextFree := by
  intro first second cells
  refine congrArg Prod.fst (Expr.evaluate_congr first second cells cells Expr.readsBeyondRow ?_ expression
    rowOnly).1
  intro node allowed
  cases node <;> simp_all [Expr.readsBeyondRow, Expr.readsBeyondRowAndParameters, Expr.ReadsAgree]

end Belay.Sqlite.Model.Resolved
