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

/-- For every positive integer, multiplying two integers by it keeps their order. Proof sketch: the three cases of
the order of the integers; a product with a positive number keeps a strict order and an equality. -/
theorem Int.compare_mul_positive (first second scale : Int) (positive : 0 < scale) :
    Ord.compare (first * scale) (second * scale) = Ord.compare first second := by
  rcases Int.lt_trichotomy first second with less | equal | greater
  · rw [Int.compare_eq_lt.2 less, Int.compare_eq_lt.2 (Int.mul_lt_mul_of_pos_right less positive)]
  · rw [equal, Int.compare_eq_eq.2 rfl, Int.compare_eq_eq.2 rfl]
  · rw [Int.compare_eq_gt.2 greater, Int.compare_eq_gt.2 (Int.mul_lt_mul_of_pos_right greater positive)]

/-- For every pair of integer values, the SQLite comparison agrees with integer order.
Proof sketch: the ranks agree and the scale is positive, so {name}`Int.compare_mul_positive`
reduces the scaled comparison to the original one. -/
theorem Value.compare_integer (first second : Int) :
    Value.compare (.integer first) (.integer second) = Ord.compare first second := by
  have positive : (0 : Int) < 2 ^ 1074 := Int.pow_pos (by decide)
  simp only [Value.compare, compareLex, compareOn, Value.rank, Value.scaled, Value.bytes,
    Int.compare_mul_positive _ _ _ positive]
  cases Ord.compare first second <;> rfl

/-- Every text value has rank two. Proof sketch: compute its rank. -/
theorem Value.rank_text (bytes : List UInt8) : (Value.text bytes).rank = 2 := by rfl

/-- Two values with different ranks cannot compare equal. Proof sketch:
the first comparison in {name}`Value.compare` orders the ranks. -/
theorem Value.compare_ne_of_rank_ne {x y : Value} (h : x.rank ≠ y.rank) :
    x.compare y ≠ .eq := by
  intro eq
  simp only [Value.compare, compareLex, compareOn, Ordering.then_eq_eq] at eq
  exact h (Nat.compare_eq_eq.mp eq.1)

/-- Every integer sorts before every text value. Proof sketch: their ranks
are one and two, so the first comparison decides the order. -/
theorem Value.compare_integer_text (n : Int) (bytes : List UInt8) :
    Value.compare (.integer n) (.text bytes) = .lt := by
  simp only [Value.compare, compareLex, compareOn, Value.rank, Ordering.then]
  rfl

/-- Every SQL text value follows every integer in the storage class order.
Proof sketch: text has rank two and integers have rank one. -/
theorem Value.compare_text_integer (bytes : List UInt8) (n : Int) :
    Value.compare (.text bytes) (.integer n) = .gt := by
  simp only [Value.compare, compareLex, compareOn, Value.rank, Ordering.then]
  rfl

/-- Every blob follows every integer in the storage class order.
Proof sketch: blobs have rank three and integers have rank one. -/
theorem Value.compare_blob_integer (bytes : List UInt8) (n : Int) :
    Value.compare (.blob bytes) (.integer n) = .gt := by
  simp only [Value.compare, compareLex, compareOn, Value.rank, Ordering.then]
  rfl

/-- Blobs and integers have distinct ranks. Proof sketch: compare three with one. -/
theorem Value.rank_blob_ne_integer (bytes : List UInt8) (number : Int) :
    (Value.blob bytes).rank ≠ (Value.integer number).rank := by simp [Value.rank]

/-- Blobs and REALs have distinct ranks. Proof sketch: a REAL has rank zero or one,
and a blob has rank three. -/
theorem Value.rank_blob_ne_real (bytes : List UInt8) (bits : UInt64) :
    (Value.blob bytes).rank ≠ (Value.real bits).rank := by
  simp only [Value.rank]
  split <;> omega

end Belay.Sqlite.Model
