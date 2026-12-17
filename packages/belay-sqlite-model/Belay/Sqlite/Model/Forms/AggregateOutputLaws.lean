module

public import Belay.Sqlite.Model.Forms.ResolvedExprForm
import all Belay.Sqlite.Model.Forms.ResolvedExprForm

public section

set_option doc.verso true

/-! Inspect the result of an aggregate without running the query. -/

namespace Belay.Sqlite.Model.Resolved

/-- Counting rows never selects a particular input row by a minimum or maximum.
Proof sketch: specialize the deciding aggregate to COUNT. -/
theorem Aggregate.minOrMax_countRows : Aggregate.countRows.minOrMax = none := by rfl

/-- An aggregate output inherits the failure flag of its aggregate function.
Proof sketch: expand the output test for an aggregate column. -/
theorem Output.canFail_aggregate (a : Aggregate) : (Output.aggregate a).canFail = a.canFail := by rfl

end Belay.Sqlite.Model.Resolved
