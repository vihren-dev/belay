module

public import Belay.Sqlite.Model.Resolution.Exec -- shake: keep (ADR 0036 D4)

public section

set_option doc.verso true

/-! This module identifies whether a resolved statement reads the clock, based on the
clock-reading expressions it contains. -/

namespace Belay.Sqlite.Model.Resolved

/-- Whether a statement reads the clock: it has an expression that reads it
({name}`Expr.readsClock`, {name}`Statement.clockExpressions`). The execution gives a
statement that does not the clock value 0, which it does not read ({lit}`runSqlAt`). -/
def Statement.readsClock (statement : Statement) : Bool :=
  statement.clockExpressions.any Expr.readsClock

end Belay.Sqlite.Model.Resolved
