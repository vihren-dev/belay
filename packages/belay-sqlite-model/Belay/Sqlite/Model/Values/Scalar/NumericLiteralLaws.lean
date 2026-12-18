module

public import Belay.Sqlite.Model.Values.Scalar.Values
import all Belay.Sqlite.Model.Values.Scalar.Values

public section

set_option doc.verso true

/-! Literal one is the constant projection in simple SELECT proofs. -/

namespace Belay.Sqlite.Model

/-- The unsigned decimal token for one denotes integer one.
Proof sketch: decimal parsing consumes one digit within the signed integer range. -/
theorem numericValue_one : numericValue "1" false = .integer 1 := by decide +kernel

end Belay.Sqlite.Model
