module

public import Belay.Sqlite.Model.Expressions.ExprFault
public import Belay.Sqlite.Model.Catalog.Exec -- shake: keep (ADR 0036 D4)
import Belay.Sqlite.Model.Catalog.LiteralPreservationLaws
import Belay.Sqlite.Model.Values.Scalar.StoreValueLaws

import all Belay.Sqlite.Model.Expressions.Arithmetic
import all Belay.Sqlite.Model.Expressions.Comparison
import all Belay.Sqlite.Model.Expressions.ExprEval
import all Belay.Sqlite.Model.Expressions.ExprFault
import all Belay.Sqlite.Model.Expressions.Functions
import all Belay.Sqlite.Model.Expressions.IntegerCompareLaws
import all Belay.Sqlite.Model.Expressions.Scalar
import all Belay.Sqlite.Model.Expressions.Truth
public import Belay.Sqlite.Model.Expressions.Comparison
public import Belay.Sqlite.Model.Values.Exec

public section

set_option doc.verso true

/-! Storage classes and probes for equality lookups. -/

namespace Belay.Sqlite.Model

/-- For every collation and value, the collation key of the value has the same storage class
({name}`Value.rank`) as the value. Proof sketch: case analysis on the collation and the value. -/
theorem Collation.key_rank (collation : Collation) (value : Value) : (collation.key value).rank = value.rank := by
  cases collation <;> cases value <;> simp [Collation.key, Value.rank_text]

/-- For every collation and two values of different storage classes ({name}`Value.rank`), the comparison of the
values under the collation is not {lean}`Ordering.eq`. Proof sketch: the comparison starts with the ranks of the
keys ({name}`Collation.key_rank`), which differ. -/
theorem Collation.compare_ne_of_rank_ne (collation : Collation) {first second : Value}
    (different : first.rank ≠ second.rank) : collation.compare first second ≠ .eq := by
  apply Value.compare_ne_of_rank_ne
  rwa [Collation.key_rank, Collation.key_rank]

namespace Resolved

/-- The value that a stored cell is compared with in {lit}`c = v`, for a comparison with the affinity of the column
({name}`comparisonOperands`): with INTEGER, REAL or NUMERIC affinity the value after
{name}`numericOperand`; with TEXT affinity the value after {name}`Value.store` of TEXT; with BLOB affinity or none the
value itself. -/
def comparisonProbe : Option Affinity → Value → Value
  | some .integer, value | some .real, value | some .numeric, value => numericOperand value
  | some .text, value => Value.store .text value
  | some .blob, value | none, value => value

/-- For every cell and affinity of INTEGER, REAL or NUMERIC: if the cell is in the form that a column of the affinity
stores ({name}`LiteralData.storedForm`), {name}`numericOperand` leaves it as it is. Proof sketch: only TEXT can change;
the store of a TEXT is its {name}`numericText`, or for REAL the read of that, which leaves a TEXT only when the
{name}`numericText` is the same TEXT. -/
theorem numericOperand_of_stored {affinity : Affinity} {cell : Value} (numeric : affinity ≠ .text ∧ affinity ≠ .blob)
    (stored : LiteralData.storedForm affinity cell = true) : numericOperand cell = cell := by
  have kept := (LiteralData.storedForm_iff _ _).mp stored
  cases cell with
  | text bytes => exact numericText_of_stored_text numeric kept
  | null | integer _ | real _ | blob _ => rfl

end Resolved
end Belay.Sqlite.Model
