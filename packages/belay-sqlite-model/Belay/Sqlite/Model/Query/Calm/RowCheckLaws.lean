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

/-- For every row, a column term reads the cell at its position. An expression term
evaluates in the plain context at time zero. Proof sketch: inspect the term. -/
theorem termValue_eq (row : Row) (term : KeyTerm) :
    termValue row term = match term with
      | .column position => row.values[position]?
      | .expression value => some (value.eval (.plain 0) row.values) := by cases term <;> rfl

/-- For every row, an unfiltered key applies. A filtered key applies when its filter
tests true in the plain context at time zero. Proof sketch: unfold the filter test. -/
theorem keyApplies_eq (key : UniqueKey) (row : Row) :
    keyApplies key row = match key.filter with
      | none => true
      | some filter => Resolved.truthy (filter.eval (.plain 0) row.values) := by rfl

/-- For every table shape and row, the check succeeds exactly when each
declared CHECK accepts that row. Proof sketch: unfold the list check. -/
theorem checksHold_eq (shape : CatalogTable) (row : Row) :
    checksHold shape row = shape.allChecks.all (checkHolds row) := by rfl

end Belay.Sqlite.Model.LiteralData
