import Belay.Sqlite.Model.Shared.Execution.Comparison
import Belay.Sqlite.Model.Bags.Sample

set_option doc.verso true
set_option exponentiation.threshold 2048

/-! The order of the rows of a result in the model. It is total, transitive and antisymmetric, so
each bag of rows has one sorted list, its sample ({name}`Belay.Sqlite.Model.Bags.Bag.sample`).
The model shows a bag of rows, whose order SQLite does not promise, as this sorted list, and
decides the equality of two bags of rows by their sorted lists.
The order is a choice of the model, not an order that SQLite gives. -/

namespace Belay.Sqlite.Model.Resolved

/-- A total order of values: {name}`Value.compare`, and among the values that it says are equal,
NULL first, an integer before a real, integers by their value and reals by their bits, so that
a NaN REAL, which the model never makes, is not equal to NULL either. For example, the integer
1 comes before the real 1.0. {name}`Value.compare` already orders two integers by their value;
the second comparison of integers makes the order total without a fact about the scale that
{name}`Value.compare` gives to an integer. -/
def compareNormal (first second : Value) : Ordering :=
  (Value.compare first second).then (match first, second with
    | .integer _, .real _ => .lt
    | .real _, .integer _ => .gt
    | .real a, .real b => compare a b
    | .integer a, .integer b => compare a b
    | .null, .integer _ | .null, .real _ | .null, .text _ | .null, .blob _ => .lt
    | .integer _, .null | .real _, .null | .text _, .null | .blob _, .null => .gt
    | .null, .null | .integer _, .text _ | .integer _, .blob _
    | .real _, .text _ | .real _, .blob _
    | .text _, .integer _ | .text _, .real _ | .text _, .text _ | .text _, .blob _
    | .blob _, .integer _ | .blob _, .real _ | .blob _, .text _ | .blob _, .blob _ => .eq)

/-- The order of two rows: column by column by {name}`compareNormal`, a shorter row first when
one is a prefix of the other. -/
def compareRows : List Value → List Value → Ordering
  | [], [] => .eq
  | [], _ :: _ => .lt
  | _ :: _, [] => .gt
  | first :: rest, other :: others => (compareNormal first other).then (compareRows rest others)

/-- Among equal SQL values the real bit pattern distinguishes every representation.
The absence of a bit pattern sorts before a real. -/
private def realBits : Value → Option UInt64
  | .real bits => some bits
  | .null | .integer _ | .text _ | .blob _ => none

/-- Among equal SQL values that are not reals, the integer value distinguishes two integers.
The absence of an integer value sorts before an integer. -/
private def integerValue : Value → Option Int
  | .integer value => some value
  | .null | .real _ | .text _ | .blob _ => none

/-- The normal comparator orders SQL values first, the real representation second and the
integer value third. Values of different storage ranks are already ordered before the
tie-breaks. Proof sketch: the proof splits on the constructors of both values; the cases with a
real remain, and each closes by a split on whether {name}`realScaled` gives a value. -/
private theorem compareNormal_lex : compareNormal =
    compareLex Value.compare (compareLex (compareOn realBits) (compareOn integerValue)) := by
  funext a b
  cases a <;> cases b <;> first | rfl | simp only [compareNormal, compareLex, compareOn,
    realBits, integerValue, Value.compare, Value.rank,
    show ∀ a b : UInt64, compare (some a) (some b) = compare a b from fun _ _ => rfl,
    show compare (none : Option Int) none = .eq from rfl, Ordering.then_eq]
  all_goals first | rfl | (generalize (realScaled _).isSome = numeric; cases numeric <;> rfl)

private instance : Std.TransCmp compareNormal := compareNormal_lex ▸ inferInstance

/-- For two model values, {name}`compareNormal` gives equality exactly when they are identical.
Proof sketch: equality gives equal SQL ranks and bytes. The tie-breaks recover the exact real
bits and the integer value. The proof uses no fact about the scaled numbers. -/
theorem compareNormal_eq_iff (first second : Value) : compareNormal first second = .eq ↔ first = second := by
  constructor
  · rw [compareNormal_lex]
    simp only [Value.compare, compareLex_eq_eq, compareOn, Std.LawfulEqCmp.compare_eq_iff_eq]
    rintro ⟨⟨rank, -, bytes⟩, bits, integers⟩
    cases first <;> cases second <;> simp_all [Value.rank, Value.bytes, realBits, integerValue]
  · rintro rfl
    exact Std.ReflCmp.compare_self

private instance : Std.LawfulEqCmp compareNormal where
  eq_of_compare := (compareNormal_eq_iff _ _).mp

/-- Row comparison is the list lexicographic comparator on normal values. -/
private theorem compareRows_lex : compareRows = List.compareLex compareNormal := by
  funext xs ys
  induction xs generalizing ys with
  | nil => cases ys <;> rfl
  | cons x xs ih => cases ys <;> first | rfl | simp [compareRows, ih, List.compareLex_cons_cons]

/-- For two rows, {name}`compareRows` gives equality exactly when they have the same length and the same value at every position.
Proof sketch: lexicographic list comparison has lawful equality because normal value comparison does. -/
theorem compareRows_eq_iff (first second : List Value) : compareRows first second = .eq ↔ first = second := by
  rw [compareRows_lex]
  exact Std.LawfulEqCmp.compare_eq_iff_eq

/-- The order of the rows of a result in the model: {lit}`a` can come before {lit}`b` when
{name}`compareRows` does not put {lit}`b` first. It is total, transitive and antisymmetric, so
each bag of rows has one sorted list ({name}`Bags.Bag.sample`). For example, the row
{lean}`[Value.integer 1]` comes before {lean}`[Value.integer 2]` and before
{lean}`[Value.integer 1, Value.null]`. Proof sketch: {name}`compareRows` is the lexicographic
comparison of {name}`compareNormal`, a transitive comparison with lawful equality, so its
{lit}`isLE` is total and transitive, and two rows that are each at most the other are equal. -/
def rowOrder : Bags.SortOrder (List Value) where
  le a b := (compareRows a b).isLE
  total a b := by
    rw [compareRows_lex, Std.OrientedCmp.eq_swap (cmp := List.compareLex compareNormal) (a := b)]
    cases List.compareLex compareNormal a b <;> rfl
  trans _ _ _ := by
    rw [compareRows_lex]
    exact Std.TransCmp.isLE_trans
  antisymm a b ab ba := by
    rw [compareRows_lex] at ab ba
    apply Std.LawfulEqCmp.eq_of_compare (cmp := List.compareLex compareNormal)
    apply Ordering.eq_eq_of_isLE_of_isLE_swap ab
    rwa [← Std.OrientedCmp.eq_swap]

/-- The equality of bags of rows, decided through their samples by {name}`rowOrder`
({name}`Bags.Bag.decEqBySample`). It has a higher priority than the decision through
permutations of the bag module, so instance search chooses it for the equality of two bags of
rows: the kernel sorts a list of each bag and compares the sorted lists. -/
instance (priority := high) rowBagDecEq : DecidableEq (Bags.Bag (List Value)) :=
  Bags.Bag.decEqBySample rowOrder

end Belay.Sqlite.Model.Resolved
