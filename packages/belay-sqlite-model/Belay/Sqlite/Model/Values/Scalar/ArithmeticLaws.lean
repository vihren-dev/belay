module

public import Belay.Sqlite.Model.Values.Core.Arithmetic
public import Belay.Sqlite.Model.Values.Scalar.Arithmetic
import all Belay.Sqlite.Model.Values.Core.Arithmetic
import all Belay.Sqlite.Model.Values.Scalar.Arithmetic

public section

set_option doc.verso true

/-! The integer range check used by exact arithmetic and running sums. -/

namespace Belay.Sqlite.Model

/-- For each integer: {name}`fitsInt64Range` holds if and only if the integer is in the range from
{name}`int64Minimum` to {name}`int64Maximum`. Proof sketch: unfold {name}`fitsInt64Range`; the
Boolean test is the two inclusive bounds. -/
theorem fitsInt64Range_iff (value : Int) :
    fitsInt64Range value = true ↔ int64Minimum ≤ value ∧ value ≤ int64Maximum := by
  simp [fitsInt64Range]

/-- The initial sum of zero fits before any input has been read.
Proof sketch: reduce the two comparisons against the signed 64-bit bounds. -/
theorem fitsInt64Range_zero : fitsInt64Range 0 = true := by decide

/-- Every integer between the signed 64-bit endpoints passes the range check.
Proof sketch: reduce the powers of two in the bounds of {name}`fitsInt64Range_iff`. -/
theorem fitsInt64Range_of_bounds {value : Int}
    (bounds : -9223372036854775808 ≤ value ∧ value ≤ 9223372036854775807) :
    fitsInt64Range value = true := by
  exact (fitsInt64Range_iff value).mpr bounds

end Belay.Sqlite.Model
