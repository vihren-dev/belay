module

public import Belay.Sqlite.Model.Values.Core.Comparison
import all Belay.Sqlite.Model.Values.Core.Comparison

public section

set_option doc.verso true

/-! Facts about the BINARY ordering used to prove properties of SQL collations. -/

namespace Belay.Sqlite.Model

/-- For every value of nonzero rank ({name}`Value.rank`), NULL comes before it in
{name}`Value.compare`. Rank 0 holds NULL and also a NaN REAL, which the model never makes and
which compares equal to NULL. Proof sketch: NULL has rank 0, and a nonzero rank is positive, so
the first comparison of {name}`Value.compare`, by rank, gives {lean}`Ordering.lt`. -/
theorem Value.compare_null (value : Value) (ranked : value.rank ≠ 0) : Value.compare .null value = .lt := by
  have before : Ord.compare (0 : Nat) value.rank = .lt := Nat.compare_eq_lt.mpr (Nat.pos_of_ne_zero ranked)
  have null : Value.rank .null = 0 := rfl
  simp only [Value.compare, compareLex, compareOn, null, before, Ordering.then]

/-- If two values compare equal, they are identical or neither is text.
Proof sketch: equal comparison implies equal ranks and bytes. Only text has rank two,
and its bytes determine the value. -/
theorem Value.compare_eq_text {first second : Value} (equal : Value.compare first second = .eq) :
    first = second ∨ (∀ bytes, first ≠ .text bytes ∧ second ≠ .text bytes) := by
  have parts := equal
  simp only [Value.compare, compareLex_eq_eq, compareOn] at parts
  have ranks : first.rank = second.rank := Std.LawfulEqCmp.eq_of_compare parts.1
  have bytes : first.bytes = second.bytes := Std.LawfulEqCmp.eq_of_compare parts.2.2
  cases first <;> cases second <;> simp_all [Value.rank, Value.bytes]
  all_goals
    have impossible := parts.1
    split at impossible <;> contradiction

end Belay.Sqlite.Model
