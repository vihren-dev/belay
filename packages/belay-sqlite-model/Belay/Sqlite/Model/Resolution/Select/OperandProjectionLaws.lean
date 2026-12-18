module

import all Belay.Sqlite.Model.Resolution.Select.OperandProjection
public import Belay.Sqlite.Model.Resolution.Select.OperandProjection
public import Belay.Sqlite.Model.Resolution.Select.OperandTraced

public section

set_option doc.verso true

/-! Resolving an operand discards only the name trace. -/

namespace Belay.Sqlite.Model

/-- For every operand: the projection of its traced form is {name}`resolveOperand`. Plain words: the two
sides are the same function. Proof sketch: the definition. -/
theorem resolveOperandTraced_drop (dqs : Bool) (scope : Scope) (shapes : SubqueryShapes) (misuse : Bool)
    (expression : Syntax.Expr) :
    (resolveOperandTraced dqs scope shapes misuse expression).drop = resolveOperand dqs scope shapes misuse expression := by rfl

end Belay.Sqlite.Model
