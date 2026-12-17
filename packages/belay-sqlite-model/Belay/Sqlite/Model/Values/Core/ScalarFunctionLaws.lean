module

public import Belay.Sqlite.Model.Values.Core.ScalarFunction
import all Belay.Sqlite.Model.Values.Core.ScalarFunction

public section

set_option doc.verso true

/-! The scalar evaluator uses this classification to discharge the cases that can fail. -/

namespace Belay.Sqlite.Model.Resolved

/-- A function can fail on its own exactly in the six cases below.
Proof sketch: inspect each constructor of the function name. -/
theorem ScalarFunction.canFail_iff (function : ScalarFunction) :
    function.canFail = true ↔ function = .abs ∨ function = .zeroblob ∨ function = .like ∨
      function = .glob ∨ function = .unistr ∨ function = .printf := by
  cases function <;> simp [ScalarFunction.canFail]

end Belay.Sqlite.Model.Resolved
