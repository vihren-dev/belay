module

import Belay.Sqlite.Model.Expressions.IntegerCompareLaws
import all Belay.Sqlite.Model.Expressions.Arithmetic
import all Belay.Sqlite.Model.Expressions.Comparison
import all Belay.Sqlite.Model.Expressions.ExprEval
import all Belay.Sqlite.Model.Expressions.ExprFault
import all Belay.Sqlite.Model.Expressions.Functions
import all Belay.Sqlite.Model.Expressions.Scalar
import all Belay.Sqlite.Model.Expressions.Truth
public import Belay.Sqlite.Model.Expressions.Comparison
public import Belay.Sqlite.Model.Values.Exec

public section

set_option doc.verso true

/-! Equality of integer keys under any collation. -/

namespace Belay.Sqlite.Model

/-- For every collation and two integers, the integers compare as equal under the collation
only when they are equal.
Proof sketch: a collation keeps an integer, and two integers of the same rank compare by their
scaled values, which are equal only for equal integers. -/
theorem Collation.compare_integer_eq (collation : Collation) (first second : Int)
    (equal : collation.compare (.integer first) (.integer second) = .eq) : first = second := by
  rw [Collation.compare_integer] at equal
  exact Int.compare_eq_eq.mp equal

end Belay.Sqlite.Model
