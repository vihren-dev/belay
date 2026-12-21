module

public import Belay.Sqlite.Model.Expressions.Scalar
import all Belay.Sqlite.Model.Expressions.Scalar

import Belay.Sqlite.Model.Values.Core.ScalarFunctionLaws

public section

set_option doc.verso true

/-! The scalar evaluator succeeds on functions classified as safe. -/

namespace Belay.Sqlite.Model.Resolved

/-- For every scalar function that cannot fail ({name}`ScalarFunction.canFail` is false) and
all argument values, {name}`ScalarFunction.apply` gives a value. Proof sketch: split on the
function, which leaves the functions that cannot fail, and on the case of
{name}`ScalarFunction.apply` for the argument list; each case of these functions is a value. -/
theorem ScalarFunction.apply_ok (function : ScalarFunction) (values : List Value)
    (safe : function.canFail = false) : ∃ value, function.apply values = .ok value := by
  have impossible := mt (ScalarFunction.canFail_iff function).mpr (by simp [safe])
  cases function <;> simp at impossible <;> unfold ScalarFunction.apply <;> split <;>
    first | exact ⟨_, rfl⟩ | simp_all

end Belay.Sqlite.Model.Resolved
