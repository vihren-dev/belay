import Belay.Sqlite.Model.Shared.Execution.Comparison
import Belay.Sqlite.Model.Bags.Sample

set_option doc.verso true
set_option exponentiation.threshold 2048

/-! The order of the rows of a result in the model. It is total, transitive and antisymmetric, so
each bag of rows has one sorted list, its sample ({name}`Belay.Sqlite.Model.Bags.Bag.sample`).
The model uses this sorted list as the normal form of rows whose order SQLite does not promise,
and decides the equality of two bags of rows by their sorted lists.
The order is a choice of the model, not an order that SQLite gives. -/

namespace Belay.Sqlite.Model.Resolved

/-- A total order of values: {name}`Value.compare`, and among the values that it says are equal
but differ, NULL first, an integer before a real, and reals by their bits, so that a NaN REAL,
which the model never makes, is not equal to NULL either. For example, the integer 1 comes
before the real 1.0. -/
def compareNormal (first second : Value) : Ordering :=
  (Value.compare first second).then (match first, second with
    | .integer _, .real _ => .lt
    | .real _, .integer _ => .gt
    | .real a, .real b => compare a b
    | .null, .integer _ | .null, .real _ | .null, .text _ | .null, .blob _ => .lt
    | .integer _, .null | .real _, .null | .text _, .null | .blob _, .null => .gt
    | .null, .null | .integer _, .integer _ | .integer _, .text _ | .integer _, .blob _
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

/-- The normal comparator orders SQL values first and the real representation second.
Values of different storage ranks are already ordered before the tie-break. -/
private theorem compareNormal_lex :
    compareNormal = compareLex Value.compare (compareOn realBits) := by
  funext a b
  cases a <;> cases b <;> first | rfl | simp only [compareNormal, compareLex, compareOn, realBits, Value.compare, Value.rank]
  all_goals first | rfl | (generalize (realScaled _).isSome = numeric; cases numeric <;> rfl)

private instance : Std.TransCmp compareNormal := compareNormal_lex ▸ inferInstance

/-- For two model values, {name}`compareNormal` gives equality exactly when they are identical.
Proof sketch: equality gives equal SQL ranks, scaled numbers and bytes. The tie-break recovers the
exact real bits. Equal scaled integers have equal integer values. -/
theorem compareNormal_eq_iff (first second : Value) : compareNormal first second = .eq ↔ first = second := by
  constructor
  · rw [compareNormal_lex]
    simp only [Value.compare, compareLex_eq_eq, compareOn, Std.LawfulEqCmp.compare_eq_iff_eq]
    rintro ⟨⟨rank, number, bytes⟩, bits⟩
    cases first <;> cases second <;> simp_all [Value.rank, Value.scaled, Value.bytes, realBits] <;> omega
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

/-- The normal form of rows whose order SQLite does not promise: sorted by {name}`compareRows`. -/
def normalForm (rows : List (List Value)) : List (List Value) :=
  Bags.stableSort rowOrder.le rows

/-- For two lists of rows, {name}`normalForm` gives the same list exactly when one is a permutation of the other.
Proof sketch: sorting permutes each input ({name}`Bags.stableSort_perm`). Conversely,
{name}`rowOrder` is a sort order, so permutations have the same sort
({name}`Bags.SortOrder.stableSort_eq_of_perm`). -/
theorem normalForm_eq_iff_perm (first second : List (List Value)) :
    normalForm first = normalForm second ↔ first.Perm second := by
  have sorted := Bags.stableSort_perm rowOrder.le
  exact ⟨fun same => (sorted first).symm.trans ((congrArg (·.Perm second) same).mpr (sorted second)),
    rowOrder.stableSort_eq_of_perm⟩

end Belay.Sqlite.Model.Resolved
