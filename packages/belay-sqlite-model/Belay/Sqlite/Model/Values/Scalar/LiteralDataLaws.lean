module

public import Belay.Sqlite.Model.Values.Scalar.LiteralData
import all Belay.Sqlite.Model.Values.Scalar.LiteralData

public section

set_option doc.verso true

namespace Belay.Sqlite.Model.LiteralData

/-- For every integer, {name}`boundedInteger` accepts exactly the signed 64-bit range.
Proof sketch: reduce the Boolean decision to its two bounds. -/
theorem boundedInteger_iff (value : Int) :
    boundedInteger value = true ↔ -(2 ^ 63 : Int) ≤ value ∧ value < 2 ^ 63 := by
  simp only [boundedInteger, decide_eq_true_eq]

end Belay.Sqlite.Model.LiteralData
