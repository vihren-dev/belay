module

public import Belay.Sqlite.Model.Bags.Exec -- shake: keep (ADR 0036 D4)
public import Belay.Sqlite.Model.Values.Core.Names

public section

set_option doc.verso true

/-! Storage class ordering and collations. -/

namespace Belay.Sqlite.Model

/-- The exact number of a REAL value's IEEE 754 bits, times {lit}`2^1074`, so that
every finite double is an integer and compares exactly with an integer value
times the same factor. Infinities are {lit}`±2^2200`, beyond every finite double.
{lean}`(none : Option Int)` for a NaN bit pattern. -/
def realScaled (bits : UInt64) : Option Int :=
  let sign : Int := if bits >>> 63 = 1 then -1 else 1
  let exponent := ((bits >>> 52) &&& 0x7FF).toNat
  let fraction := (bits &&& 0xFFFFFFFFFFFFF).toNat
  if exponent = 0x7FF then (if fraction = 0 then some (sign * 2 ^ 2200) else none)
  else if exponent = 0 then some (sign * fraction)
  else some (sign * ((2 ^ 52 + fraction) * 2 ^ (exponent - 1)))

/-- The storage class order of SQLite: NULL is less than every other value
(R-08551-61977), a number is less than any TEXT or BLOB (R-14505-63184), and a TEXT
is less than a BLOB (R-64324-28127). A NaN REAL ranks as NULL, because SQLite
stores a NaN as NULL. -/
def Value.rank : Value → Nat
  | .null => 0
  | .integer _ => 1
  | .real bits => if (realScaled bits).isSome then 1 else 0
  | .text _ => 2
  | .blob _ => 3

/-- The exact number of a numeric value times {lit}`2^1074`; zero for other values.
An integer and a REAL with the same mathematical value have the same number. -/
def Value.scaled : Value → Int
  | .integer value => value * 2 ^ 1074
  | .real bits => (realScaled bits).getD 0
  | .null | .text _ | .blob _ => 0

/-- The bytes of a TEXT or BLOB value; empty for other values. Bytes compare as
{lit}`memcmp` does, which is SQLite's BINARY collation (R-53528-47027). -/
def Value.bytes : Value → List UInt8
  | .text bytes | .blob bytes => bytes
  | .null | .integer _ | .real _ => []

/-- SQLite's comparison of two values: by storage class, then numerically, then by
bytes. Two values compare as equal exactly when they are both NULL, or numbers with
the same value, or TEXT or BLOB values with the same bytes. -/
def Value.compare : Value → Value → Ordering :=
  compareLex (compareOn Value.rank) (compareLex (compareOn Value.scaled) (compareOn Value.bytes))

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

/-- Compiled comparison for {name}`Value.compare`. Two integers use their native order.
For example, 2 precedes 10 without scaling. Use {name}`Value.compare` in proofs. -/
def Value.compareFast (x y : Value) : Ordering :=
  match x, y with
  | .integer a, .integer b => Ord.compare a b
  | _, _ => Value.compare x y

/-- For every pair of values, {name}`Value.compare` and {name}`Value.compareFast`
give the same ordering. Split on both storage classes. Only the integer pair needs
{name}`Value.compare_integer`. -/
@[csimp] theorem Value.compare_eq_compareFast : @Value.compare = @Value.compareFast := by
  funext x y
  cases x <;> cases y <;> first | rfl | exact Value.compare_integer _ _

/-- For all values, {name}`Value.compare` is a transitive, oriented comparison: a total
preorder, as a sort and a grouping need. The proof is the core instance for a
lexicographic combination of keyed comparisons. -/
instance : Std.TransCmp Value.compare := by
  unfold Value.compare; exact inferInstance

/-- A collating sequence of SQLite (ADR 0014, D3): how TEXT values compare. {lit}`BINARY`
compares bytes, {lit}`NOCASE` compares with ASCII letters folded, and {lit}`RTRIM` compares
without trailing spaces. Values of other storage classes compare the same under each. Use
{lean}`Collation.binary` where SQLite names no collation. -/
inductive Collation where
  /-- {lit}`BINARY`: the bytes. -/
  | binary
  /-- {lit}`NOCASE`: the bytes with ASCII capitals folded to lowercase. -/
  | nocase
  /-- {lit}`RTRIM`: the bytes without trailing spaces. -/
  | rtrim
  deriving Repr, DecidableEq

/-- The built-in collation that a name names, with ASCII case ignored: {lit}`BINARY`,
{lit}`NOCASE` or {lit}`RTRIM`; none for any other name, which SQLite refuses with
{lit}`no such collation sequence`. -/
def Collation.named? (name : Identifier) : Option Collation :=
  if name.isKeyword (bytes! "binary") then some .binary
  else if name.isKeyword (bytes! "nocase") then some .nocase
  else if name.isKeyword (bytes! "rtrim") then some .rtrim
  else none

end Belay.Sqlite.Model

set_option exponentiation.threshold 2048

/-! The order of the rows of a result in the model. It is total, transitive and antisymmetric, so
each bag of rows has one sorted list, its sample ({name}`Belay.Sqlite.Model.Bags.Bag.sample`).
The model shows a bag of rows, whose order SQLite does not promise, as this sorted list, and
decides the equality of two bags of rows by their sorted lists.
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
