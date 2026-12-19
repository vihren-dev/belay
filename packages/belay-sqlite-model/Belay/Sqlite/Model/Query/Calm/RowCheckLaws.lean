module

import Belay.Sqlite.Model.Expressions.ComparisonOrderLaws
import Belay.Sqlite.Model.Expressions.UniqueLookupCompareLaws
import all Belay.Sqlite.Model.Query.Calm.RowChecks
public import Belay.Sqlite.Model.Query.Calm.RowChecks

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

/-- Two cells conflict under a collation exactly when both are non-NULL and
compare as equal. Proof sketch: split the Boolean conjunction and translate
Boolean equality to equality. -/
theorem keyCellsEqual_iff (first second : Value) (collation : Collation) :
    keyCellsEqual first second collation = true ↔
      (first ≠ .null ∧ second ≠ .null) ∧ collation.compare first second = .eq := by
  simp only [keyCellsEqual, Bool.and_eq_true, bne_iff_ne, beq_iff_eq]

end Belay.Sqlite.Model.LiteralData

namespace Belay.Sqlite.Model
namespace Resolved

/-- For every affinity of the comparison, collation, two cells and a value: if, when the comparison
has an affinity, each cell is in the stored form of that affinity ({name}`LiteralData.storedForm`; with no
affinity nothing is required of the cells), and the comparison {lit}`cell = value` is true for both cells
({name}`comparisonOperands`, {name}`truthy`), then the two cells conflict as key cells
({name}`LiteralData.keyCellsEqual`) under the collation. Proof sketch: each cell is not NULL and equal to the probe of
the value ({name}`cell_eq_probe`); equality under a collation is symmetric and transitive. -/
theorem keyCellsEqual_of_accepted {affinity : Option Affinity} {collation : Collation} {first second value : Value}
    (firstStored : ∀ column, affinity = some column → LiteralData.storedForm column first = true)
    (secondStored : ∀ column, affinity = some column → LiteralData.storedForm column second = true)
    (firstAccepted : truthy (Comparison.eq.apply (comparisonOperands affinity first value).1
      (comparisonOperands affinity first value).2 collation) = true)
    (secondAccepted : truthy (Comparison.eq.apply (comparisonOperands affinity second value).1
      (comparisonOperands affinity second value).2 collation) = true) :
    LiteralData.keyCellsEqual first second collation = true := by
  obtain ⟨firstPresent, firstEqual⟩ := cell_eq_probe firstStored firstAccepted
  obtain ⟨secondPresent, secondEqual⟩ := cell_eq_probe secondStored secondAccepted
  rw [LiteralData.keyCellsEqual_iff]
  exact ⟨⟨firstPresent, secondPresent⟩, Std.TransCmp.eq_trans firstEqual (Std.OrientedCmp.eq_symm secondEqual)⟩

end Resolved

end Belay.Sqlite.Model
