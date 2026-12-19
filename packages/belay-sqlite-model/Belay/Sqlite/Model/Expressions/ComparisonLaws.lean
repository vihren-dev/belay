module

public import Belay.Sqlite.Model.Expressions.Comparison
import all Belay.Sqlite.Model.Expressions.Comparison

import Belay.Sqlite.Model.Values.Core.ComparisonLaws
import Belay.Sqlite.Model.Expressions.ComparisonOrderLaws

public section

set_option doc.verso true

/-! Laws relating BINARY value equality to the built-in collations. -/

namespace Belay.Sqlite.Model

/-- For any two values, BINARY collation uses the comparison of the values themselves.
Proof sketch: unfold the two BINARY keys, which preserve the values. -/
theorem Collation.binary_compare_eq (first second : Value) :
    Collation.binary.compare first second = Value.compare first second := by rfl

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

/-- For every value and byte list, a BINARY comparison with the text of those bytes
gives equality exactly when the value is text with the same bytes. In particular,
NULL and numeric values never compare equal to text.
Proof sketch: BINARY keeps both values unchanged. Equal values compare
equal, and the alternative in {name}`Value.compare_eq_text` excludes text. -/
theorem Collation.binary_compare_text (value : Value) (bytes : List UInt8) :
    Collation.binary.compare value (.text bytes) = .eq ↔ value = .text bytes := by
  constructor
  · intro same
    have unchanged : Collation.binary.key value = value := by cases value <;> rfl
    rw [Collation.compare, unchanged] at same
    rcases Value.compare_eq_text (second := .text bytes) same with eq | neither
    · exact eq
    · exact absurd rfl (neither bytes).2
  · rintro rfl
    exact Std.ReflCmp.compare_self (cmp := Collation.binary.compare)

end Belay.Sqlite.Model
