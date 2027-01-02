module

public import BelaySqliteDomain.Values.Core.Comparison
import all BelaySqliteDomain.Values.Core.Comparison

public section

set_option doc.verso true

/-! Proofs needed to construct the order used to compare bags of result rows.
Statement preparation only needs the underlying value operations. -/

namespace Belay.Sqlite.Model

/-- For all values, {name}`Value.compare` is a transitive, oriented comparison: a total
preorder, as a sort and a grouping need. The proof is the core instance for a
lexicographic combination of keyed comparisons. -/
instance : Std.TransCmp Value.compare := by
  unfold Value.compare; exact inferInstance

end Belay.Sqlite.Model

set_option exponentiation.threshold 2048

namespace Belay.Sqlite.Model.Resolved

/-- Among equal SQL values the real bit pattern distinguishes every representation.
The absence of a bit pattern sorts before a real. -/
private def realBits : Value → Option UInt64
  | .real bits => some bits
  | .null | .integer _ | .text _ | .blob _ => none

/-- The normal comparator orders SQL values first and the real representation second.
Values of different storage ranks are already ordered before the tie-break. -/
private theorem compareNormal_lex :
    compareNormal = compareLex Value.compare (compareOn realBits) := by
  funext a b
  cases a <;> cases b <;> first | rfl | simp only [compareNormal, compareLex, compareOn, realBits, Value.compare, Value.rank]
  all_goals first | rfl | (generalize (realScaled _).isSome = numeric; cases numeric <;> rfl)

private instance : Std.TransCmp compareNormal := compareNormal_lex ▸ inferInstance

private instance : Std.LawfulEqCmp compareNormal where
  eq_of_compare {first second} := by
    rw [compareNormal_lex]
    simp only [Value.compare, compareLex_eq_eq, compareOn, Std.LawfulEqCmp.compare_eq_iff_eq]
    rintro ⟨⟨rank, number, bytes⟩, bits⟩
    cases first <;> cases second <;> simp_all [Value.rank, Value.scaled, Value.bytes, realBits] <;> omega

/-- Row comparison is the list lexicographic comparator on normal values. -/
private theorem compareRows_lex : compareRows = List.compareLex compareNormal := by
  funext xs ys
  induction xs generalizing ys with
  | nil => cases ys <;> rfl
  | cons x xs ih => cases ys <;> first | rfl | simp [compareRows, ih, List.compareLex_cons_cons]

/-- For any two rows, {name}`compareRows` places the first before or equal
to the second, or the second before or equal to the first.
Proof sketch: swapping the arguments reverses the lexicographic comparison. -/
theorem compareRows_total (a b : List Value) :
    (compareRows a b).isLE || (compareRows b a).isLE := by
  rw [compareRows_lex, Std.OrientedCmp.eq_swap (cmp := List.compareLex compareNormal) (a := b)]
  cases List.compareLex compareNormal a b <;> rfl

/-- For any three rows, if the first precedes or equals the second and the second precedes
or equals the third under {name}`compareRows`, the first precedes or equals the third.
Rewrite the comparison as the lexicographic order and use its transitivity. -/
theorem compareRows_trans (a b c : List Value) :
    (compareRows a b).isLE → (compareRows b c).isLE → (compareRows a c).isLE := by
  rw [compareRows_lex]
  exact Std.TransCmp.isLE_trans

/-- If each of two rows precedes or equals the other under {name}`compareRows`, they are equal.
The lexicographic comparison tests equality of the exact storage representations. -/
theorem compareRows_antisymm (a b : List Value)
    (ab : (compareRows a b).isLE) (ba : (compareRows b a).isLE) : a = b := by
  rw [compareRows_lex] at ab ba
  apply Std.LawfulEqCmp.eq_of_compare (cmp := List.compareLex compareNormal)
  apply Ordering.eq_eq_of_isLE_of_isLE_swap ab
  rwa [← Std.OrientedCmp.eq_swap]

end Belay.Sqlite.Model.Resolved
