module

import Belay.Sqlite.Model.Expressions.ComparisonOrderLaws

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

/-- For every two values and collation: if they conflict as key cells ({name}`keyCellsEqual`),
they conflict in the other order. Proof sketch: the comparison of a collation is oriented
({lit}`Std.OrientedCmp`). -/
theorem keyCellsEqual_symm {first second : Value} {collation : Collation}
    (equal : keyCellsEqual first second collation = true) : keyCellsEqual second first collation = true := by
  simp only [keyCellsEqual, Bool.and_eq_true, beq_iff_eq] at equal ⊢
  exact ⟨⟨equal.1.2, equal.1.1⟩, Std.OrientedCmp.eq_symm equal.2⟩

/-- For every three values and collation: if the first conflicts with the second and the second
with the third as key cells ({name}`keyCellsEqual`), the first conflicts with the third. Proof sketch: the comparison of a collation is transitive
({lit}`Std.TransCmp`). -/
theorem keyCellsEqual_trans {first second third : Value} {collation : Collation}
    (left : keyCellsEqual first second collation = true) (right : keyCellsEqual second third collation = true) :
    keyCellsEqual first third collation = true := by
  simp only [keyCellsEqual, Bool.and_eq_true, beq_iff_eq] at left right ⊢
  exact ⟨⟨left.1.1, right.1.2⟩, Std.TransCmp.eq_trans left.2 right.2⟩

end Belay.Sqlite.Model.LiteralData
