module

public import Belay.Sqlite.Model.Expressions.Comparison
import all Belay.Sqlite.Model.Expressions.Comparison

import Belay.Sqlite.Model.Values.Core.ComparisonLaws
import Belay.Sqlite.Model.Expressions.ComparisonOrderLaws

public section

set_option doc.verso true

/-! Laws relating BINARY value equality to the built-in collations. -/

namespace Belay.Sqlite.Model

/-- For every pair of values equal under BINARY comparison, every built-in collation
also compares them as equal. Proof sketch: equal ranks and byte strings settle text;
the other storage classes retain the BINARY comparison. -/
theorem Collation.compare_eq_of_binary {first second : Value} (equal : Value.compare first second = .eq)
    (collation : Collation) : collation.compare first second = .eq := by
  rcases Value.compare_eq_text equal with same | neither
  · subst second
    exact Std.ReflCmp.compare_self (cmp := collation.compare)
  have unchanged (value : Value) (other : ∀ bytes, value ≠ .text bytes) :
      collation.key value = value := by
    cases value <;> cases collation <;> first | rfl | exact absurd rfl (other _)
  rw [Collation.compare, unchanged first (fun bytes => (neither bytes).1),
    unchanged second (fun bytes => (neither bytes).2)]
  exact equal

end Belay.Sqlite.Model
