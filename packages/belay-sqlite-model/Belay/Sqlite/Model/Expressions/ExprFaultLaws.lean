module

public import Belay.Sqlite.Model.Expressions.ExprFault
import all Belay.Sqlite.Model.Expressions.ExprFault

public section

set_option doc.verso true

/-! The plain evaluation context supplies a quiet subquery callback. -/

namespace Belay.Sqlite.Model.Resolved

/-- Every plain context is quiet. Its empty run has no fault by definition. -/
theorem EvalContext.plain_quiet (clock : Int) : (EvalContext.plain clock).Quiet :=
  fun _ _ => rfl

end Belay.Sqlite.Model.Resolved
