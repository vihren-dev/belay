module

public import Belay.Sqlite.Model.Resolution.Select.QueryAffinity
import all Belay.Sqlite.Model.Resolution.Select.QueryAffinity

public section

set_option doc.verso true

/-! Symmetry and integer operands of SQLite comparison affinity. -/

namespace Belay.Sqlite.Model

/-- For every two affinities, the comparison affinity ({name}`comparisonAffinity`) does not depend on the order
of the operands. Proof sketch: case analysis; two affinities give NUMERIC if either is numeric, which is
symmetric. -/
theorem comparisonAffinity_comm (left right : Option Affinity) :
    comparisonAffinity left right = comparisonAffinity right left := by
  rcases left with _ | left <;> rcases right with _ | right <;> simp [comparisonAffinity, Bool.or_comm]

/-- If one operand has INTEGER affinity, as a rowid alias column has, the comparison affinity is not TEXT, whatever
affinity the other operand has. Proof sketch: two affinities give NUMERIC, and a missing affinity gives INTEGER. -/
theorem comparisonAffinity_integer_ne_text (other : Option Affinity) :
    comparisonAffinity (some .integer) other ≠ some .text := by
  rcases other with _ | other <;> simp [comparisonAffinity]
  split <;> simp

/-- For every pair of nonnumeric affinities the comparison affinity is BLOB.
Proof sketch: neither argument selects the numeric branch. -/
theorem comparisonAffinity_nonnumeric {left right : Affinity}
    (first : numericAffinity left = false) (second : numericAffinity right = false) :
    comparisonAffinity (some left) (some right) = some .blob := by
  simp [comparisonAffinity, first, second]

/-- BLOB affinity is nonnumeric. Proof sketch: unfold the BLOB case. -/
theorem numericAffinity_blob : numericAffinity .blob = false := by rfl

/-- TEXT affinity is nonnumeric. Proof sketch: unfold the TEXT case. -/
theorem numericAffinity_text : numericAffinity .text = false := by rfl

end Belay.Sqlite.Model
