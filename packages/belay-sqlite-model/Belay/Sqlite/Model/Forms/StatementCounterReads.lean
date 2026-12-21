module

public import Belay.Sqlite.Model.Forms.ResolvedExprForm
import Belay.Sqlite.Model.Forms.ExprAny -- shake: keep (Verso reference to Expr.any)

public section

set_option doc.verso true

/-! This predicate lets statement analysis recognize counter reads without evaluating the expression. -/

namespace Belay.Sqlite.Model.Resolved

/-- Whether the expression itself is a call of the counter function of the kind; its parts are
not inspected. Use it with {name}`Expr.any`. -/
def Expr.readsCounterHere (kind : CounterKind) : Expr → Bool
  | .counter other => other = kind
  | .column _ | .literal _ | .compare .. | .and .. | .or .. | .not _ | .isNull .. | .arithmetic .. | .cast ..
  | .coalesce .. | .json .. | .now _ | .date .. | .scalar .. | .exists .. | .inQuery .. | .subquery _ | .inList ..
  | .aggregateValue _ | .parameter _ => false

end Belay.Sqlite.Model.Resolved
