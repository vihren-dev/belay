module

public import Belay.Sqlite.Model.Query.Calm.RowChecks
import all Belay.Sqlite.Model.Query.Calm.RowChecks

public section

set_option doc.verso true

namespace Belay.Sqlite.Model.LiteralData

/-- Each row passes a CHECK constraint exactly when its condition evaluates to NULL
or a true value in the plain context at time zero. Proof sketch: unfold the check. -/
theorem checkHolds_eq (row : Row) (check : CheckConstraint) :
    checkHolds row check =
      let value := check.condition.eval (.plain 0) row.values
      value.isNull || Resolved.truthy value := by rfl

end Belay.Sqlite.Model.LiteralData
