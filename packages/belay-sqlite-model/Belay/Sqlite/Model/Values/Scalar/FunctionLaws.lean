module

public import Belay.Sqlite.Model.Values.Core.Operators
public import Belay.Sqlite.Model.Values.Scalar.Arithmetic
public import Belay.Sqlite.Model.Values.Scalar.Printf
public import Belay.Sqlite.Model.Values.Scalar.Values
import Belay.Sqlite.Model.Values.Scalar.NumericText
import all Belay.Sqlite.Model.Values.Core.Names
import all Belay.Sqlite.Model.Values.Core.Operators
import all Belay.Sqlite.Model.Values.Scalar.Arithmetic
import all Belay.Sqlite.Model.Values.Scalar.NumericText
import all Belay.Sqlite.Model.Values.Scalar.Printf
import all Belay.Sqlite.Model.Values.Scalar.Values

public section

set_option doc.verso true

/-! The integer range check used by exact arithmetic and running sums. -/

namespace Belay.Sqlite.Model

/-- For each integer: {name}`fitsInt64Range` holds if and only if the integer is in the range from
{name}`int64Minimum` to {name}`int64Maximum`. Proof sketch: unfold {name}`fitsInt64Range`; the
Boolean test is the two inclusive bounds. -/
theorem fitsInt64Range_iff (value : Int) :
    fitsInt64Range value = true ↔ int64Minimum ≤ value ∧ value ≤ int64Maximum := by
  simp [fitsInt64Range]

/-- {name}`fitsInt64Range` holds for the integer 0.
Proof sketch: reduce the two comparisons against the signed 64-bit bounds. -/
theorem fitsInt64Range_zero : fitsInt64Range 0 = true := by decide

/-- Every integer between the signed 64-bit endpoints passes the range check.
Proof sketch: reduce the powers of two in the bounds of {name}`fitsInt64Range_iff`. -/
theorem fitsInt64Range_of_bounds {value : Int}
    (bounds : -9223372036854775808 ≤ value ∧ value ≤ 9223372036854775807) :
    fitsInt64Range value = true := by
  exact (fitsInt64Range_iff value).mpr bounds

/-! Sufficient conditions for LIKE, GLOB and formatted text to return SQL values. -/

namespace Resolved
namespace CallSafety

/-- An escape passes the LIKE check if it has no text or if its text has exactly one
byte that is not a UTF-8 continuation byte. -/
def ValidEscape (v : Value) : Prop :=
  ∀ bytes, cText? v = some bytes → (bytes.filter fun byte => byte &&& 0xC0 != 0x80).length = 1

/-- For every dialect, pattern, subject and optional escape, {name}`likeResult` returns
a SQL value if the pattern fits {name}`likePatternLimit` and every supplied escape satisfies
{name}`ValidEscape`. Proof sketch: split on the optional escape and its text, then use
the count of bytes that are not UTF-8 continuation bytes. -/
theorem likeResult_ok (dialect : PatternDialect) (p s : Value) (escape : Option Value)
    (size : ¬ likePatternLimit < p.textBytes.length)
    (valid : ∀ v ∈ escape, ValidEscape v) :
    ∃ value, likeResult dialect p s escape = .ok value := by
  unfold likeResult
  simp only [size, ↓reduceIte]
  cases escape with
  | none => exact ⟨_, rfl⟩
  | some v =>
    cases h : cText? v with
    | none => simp [h, Except.map]
    | some bytes =>
      simp [h, valid v rfl bytes h, Except.map]

/-- For every format and list of arguments, if the formatter succeeds on
the text bytes of the format whenever present, printf returns a SQL value.
Proof sketch: NULL gives NULL. Otherwise map the formatted bytes to TEXT. -/
theorem printfValue_ok (fmt : Value) (rest : List Value)
    (h : ∀ bytes, cText? fmt = some bytes →
      ∃ out, printfFrom bytes.toArray (bytes.length + 1) 0 rest = .ok out) :
    ∃ value, printfValue (fmt :: rest) = .ok value := by
  cases eq : cText? fmt with
  | none => exact ⟨.null, by simp [printfValue, eq]⟩
  | some bytes =>
    obtain ⟨out, ok⟩ := h bytes eq
    exact ⟨.text out, by simp [printfValue, eq, ok, Except.map]⟩

/-- {name}`printfValue` returns NULL with no arguments. Proof sketch: compute the empty case. -/
theorem printfValue_nil : printfValue [] = .ok .null := by rfl

end CallSafety

/-- For every REAL, {name}`Value.store` at NUMERIC affinity applies
{name}`integerAffinity` to its bits. Proof sketch: unfold both storage cases. -/
theorem store_numeric_real (bits : UInt64) :
    Value.store .numeric (.real bits) = integerAffinity bits := by rfl

/-- Every REAL compares equal to its {name}`integerAffinity` result.
Proof sketch: if {name}`wholeReal` returns an integer, its last test
is this comparison. Otherwise the value compares equal to itself. -/
theorem integerAffinity_compare (bits : UInt64) :
    Value.compare (.real bits) (integerAffinity bits) = .eq := by
  unfold integerAffinity wholeReal
  split
  · rename_i h
    dsimp only at h
    split at h
    · rename_i eq
      cases h
      simp only [Bool.and_eq_true, beq_iff_eq] at eq
      exact eq.2
    · contradiction
  · exact Std.ReflCmp.compare_self (cmp := Value.compare)

/-- For all bits, {name}`integerAffinity` gives a number, not NULL. Proof sketch: it gives an integer
or a REAL. -/
theorem integerAffinity_isNull (bits : UInt64) : (integerAffinity bits).isNull = false := by
  unfold integerAffinity; split <;> rfl

/-- For all text bytes, the number-or-text of {name}`numericText` is not NULL. Proof sketch: the
text stays text, or {name}`textNumber` gives an integer or the result of {name}`integerAffinity`. -/
theorem numericText_isNull (bytes : List UInt8) : (numericText bytes).isNull = false := by
  unfold numericText textNumber
  rcases atof bytes with ⟨double, code⟩
  dsimp only
  split
  · rfl
  · split
    · rfl
    · exact integerAffinity_isNull _

/-- For every value, {name}`numericStore` gives NULL exactly for NULL. Proof sketch: a REAL becomes
the result of {name}`integerAffinity`, a text the result of {name}`numericText`, and the others stay. -/
theorem numericStore_isNull (value : Value) : (numericStore value).isNull = value.isNull := by
  cases value
  case real bits => exact integerAffinity_isNull bits
  case text bytes => exact numericText_isNull bytes
  all_goals rfl

/-- For every value, {name}`realRead` gives NULL exactly for NULL. Proof sketch: a number becomes a
REAL, and the others stay. -/
theorem realRead_isNull (value : Value) : (realRead value).isNull = value.isNull := by
  cases value <;> rfl

/-- For every affinity and value, {name}`Value.store` with the affinity gives NULL exactly for NULL. Proof
sketch: case analysis on the affinity and the value; a stored number or text is never NULL. -/
theorem store_isNull (affinity : Affinity) (value : Value) : (Value.store affinity value).isNull = value.isNull := by
  cases affinity <;> cases value <;> simp only [Value.store] <;>
    first
    | rfl
    | exact numericStore_isNull _
    | (rw [realRead_isNull]; exact numericStore_isNull _)

end Resolved

namespace LiteralData

/-- For every integer, {name}`boundedInteger` accepts exactly the signed 64-bit range.
Proof sketch: reduce the Boolean decision to its two bounds. -/
theorem boundedInteger_iff (value : Int) :
    boundedInteger value = true ↔ -(2 ^ 63 : Int) ≤ value ∧ value < 2 ^ 63 := by
  simp only [boundedInteger, decide_eq_true_eq]

end LiteralData

/-! Literal one is the constant projection in simple SELECT proofs. -/

/-- The unsigned decimal token for one denotes integer one.
Proof sketch: decimal parsing consumes one digit within the signed integer range. -/
theorem numericValue_one : numericValue "1" false = .integer 1 := by decide +kernel

/-! Laws of store-time affinity (ADR 0012, amendment 1, "Proofs"): storing a stored value
again changes nothing, which is the key lemma for the stored form of {lit}`Conforms`, and
TEXT affinity never stores a number. -/

/-- For all bits, {name}`positiveZero` applied twice equals {name}`positiveZero` applied once.
Proof sketch: after one application the bits are not {name}`negativeZeroBits`, so the
second application keeps them. -/
theorem positiveZero_positiveZero (bits : UInt64) : positiveZero (positiveZero bits) = positiveZero bits := by
  unfold positiveZero
  split
  · simp [negativeZeroBits]
  · simp

/-- For all bits, {name}`numericStore` of the result of {name}`integerAffinity` is that
result. Proof sketch: an integer stays, and a REAL result has the original bits, for
which {name}`integerAffinity` decides the same way again. -/
theorem numericStore_integerAffinity (bits : UInt64) :
    numericStore (integerAffinity bits) = integerAffinity bits := by
  cases h : wholeReal bits <;> simp [integerAffinity, numericStore, h]

/-- For all text bytes and values: if {name}`textNumber` gives the value, then
{name}`numericStore` keeps it. Proof sketch: split on the result code of {name}`atof`;
the value is an integer, which {name}`numericStore` keeps, or a result of
{name}`integerAffinity`, which {name}`numericStore_integerAffinity` covers. -/
theorem numericStore_textNumber {bytes : List UInt8} {value : Value} (found : textNumber bytes = some value) :
    numericStore value = value := by
  unfold textNumber at found
  rcases hp : atof bytes with ⟨double, code⟩
  simp only [hp] at found
  split at found
  · cases found
  · split at found <;> cases found
    · rfl
    · exact numericStore_integerAffinity _

/-- For all text bytes, {name}`numericStore` of the result of {name}`numericText` is that
result. Proof sketch: text that is not a number stays the same text, and a number comes
from {name}`textNumber`. -/
theorem numericStore_numericText (bytes : List UInt8) :
    numericStore (numericText bytes) = numericText bytes := by
  cases h : textNumber bytes with
  | none => simp [numericText, numericStore, h]
  | some value => simp only [numericText, h, Option.getD_some]; exact numericStore_textNumber h

/-- For every value, {name}`numericStore` applied twice equals {name}`numericStore` applied
once. Proof sketch: by cases on the storage class; a REAL uses
{name}`numericStore_integerAffinity`, a TEXT {name}`numericStore_numericText`, and the
other classes do not change. -/
theorem numericStore_numericStore (value : Value) : numericStore (numericStore value) = numericStore value := by
  cases value with
  | real bits => exact numericStore_integerAffinity bits
  | text bytes => exact numericStore_numericText bytes
  | null | integer _ | blob _ => rfl

/-- For every value that {name}`numericStore` keeps, {name}`Value.store` with REAL affinity
keeps the result of {name}`realRead`. Proof sketch: a REAL result goes through
{name}`positiveZero` again, which is idempotent; NULL, TEXT and BLOB stay. -/
theorem Value.store_real_realRead (value : Value) (kept : numericStore value = value) :
    Value.store .real (realRead value) = realRead value := by
  cases value with
  | integer _ | real _ => simp only [realRead, Value.store, positiveZero_positiveZero]
  | null | blob _ => rfl
  | text _ => simp only [realRead, Value.store, kept]

/-- For every value that is not a REAL, {name}`Value.store` with REAL affinity is
{name}`realRead` of {name}`numericStore`. Proof sketch: by cases on the value; each
non-REAL case is the defining equation, and the REAL case contradicts the premise. -/
theorem Value.store_real_other (value : Value) (other : ∀ bits, value ≠ .real bits) :
    Value.store .real value = realRead (numericStore value) := by
  cases value <;> simp_all [Value.store]

/-- For every affinity and value, {name}`Value.store` applied twice with the affinity equals
{name}`Value.store` applied once: a stored value is in its stored form. Proof sketch: BLOB
and TEXT by cases; NUMERIC and INTEGER by {name}`numericStore_numericStore`; REAL by
{name}`positiveZero_positiveZero` for a REAL value and by {name}`Value.store_real_realRead`
for every other value. -/
theorem Value.store_store (affinity : Affinity) (value : Value) :
    Value.store affinity (Value.store affinity value) = Value.store affinity value := by
  cases affinity with
  | blob => rfl
  | numeric | integer => exact numericStore_numericStore value
  | text => cases value <;> rfl
  | real =>
    cases value with
    | real bits => simp only [Value.store, positiveZero_positiveZero]
    | null => rw [Value.store_real_other .null (by simp)]; exact Value.store_real_realRead _ (numericStore_numericStore _)
    | integer whole =>
      rw [Value.store_real_other (.integer whole) (by simp)]; exact Value.store_real_realRead _ (numericStore_numericStore _)
    | text bytes =>
      rw [Value.store_real_other (.text bytes) (by simp)]; exact Value.store_real_realRead _ (numericStore_numericStore _)
    | blob bytes =>
      rw [Value.store_real_other (.blob bytes) (by simp)]; exact Value.store_real_realRead _ (numericStore_numericStore _)

/-- For every affinity and value, the result of {name}`Value.store`
satisfies {name}`Value.Stored` at that affinity. Proof sketch: ordinary
storage is idempotent by {name}`Value.store_store`. -/
theorem Value.stored_store (affinity : Affinity) (value : Value) :
    Value.Stored affinity (Value.store affinity value) :=
  .inl (Value.store_store affinity value)

/-- At every affinity other than NUMERIC, every {name}`Value.Stored`
value is {name}`Value.Normalized`. Proof sketch: exclude the second
disjunct by the affinity hypothesis. -/
theorem Value.Stored.normalized {affinity : Affinity} {value : Value}
    (h : Value.Stored affinity value) (other : affinity ≠ .numeric) :
    Value.Normalized affinity value :=
  h.resolve_right fun h => other h.1

/-- For every value, {name}`Value.flexibleNumeric` produces a
{name}`Value.Stored` value at NUMERIC affinity. Proof sketch: a REAL
keeps its bits and every other input uses {name}`Value.store`. -/
theorem Value.stored_flexibleNumeric (v : Value) :
    Value.Stored .numeric v.flexibleNumeric := by
  cases v with
  | real bits => exact .inr ⟨rfl, bits, rfl⟩
  | null | integer | text | blob => rw [Value.flexibleNumeric]; exact Value.stored_store _ _

/-- For every value satisfying {name}`Value.Stored` at NUMERIC affinity,
{name}`Value.flexibleNumeric` leaves it unchanged. Proof sketch: REALs
are fixed by definition. Every other stored value is normalized. -/
theorem Value.Stored.flexibleNumeric_eq {value : Value} (h : Value.Stored .numeric value) :
    value.flexibleNumeric = value := by
  rcases h with normalized | ⟨_, bits, rfl⟩
  · cases value with
    | real => rfl
    | null | integer | text | blob => exact normalized
  · rfl

/-- For every value, two applications of {name}`Value.flexibleNumeric`
give the same result as one. Proof sketch: the first result is stored,
so {name}`Value.Stored.flexibleNumeric_eq` applies. -/
theorem Value.flexibleNumeric_idem (value : Value) :
    value.flexibleNumeric.flexibleNumeric = value.flexibleNumeric :=
  (Value.stored_flexibleNumeric value).flexibleNumeric_eq

/-- For every affinity, {name}`Value.store` keeps NULL. Proof sketch: each affinity's case
returns NULL unchanged by its definition. -/
theorem Value.store_null (affinity : Affinity) : Value.store affinity .null = .null := by
  cases affinity <;> rfl

/-- For all bytes, a TEXT value stored under INTEGER affinity is {name}`numericText` of its
bytes: the number when the text is a number, and the same TEXT otherwise. For example,
{lean}`Value.store .integer (.text [49, 50])` returns {lean}`Value.integer 12`. Proof sketch: {name}`Value.store`
under INTEGER affinity is {name}`numericStore`, which is {name}`numericText` on TEXT, by
definition. -/
theorem Value.store_integer_text (bytes : List UInt8) : Value.store .integer (.text bytes) = numericText bytes := by
  simp [Value.store, numericStore]

/-- For every byte sequence, TEXT affinity keeps the text with those bytes unchanged.
Proof sketch: the text case of {name}`Value.store` computes. -/
theorem Value.store_text_text (bytes : List UInt8) :
    Value.store .text (.text bytes) = .text bytes := by rfl

/-- For every value, BLOB affinity leaves the stored cell unchanged.
Proof sketch: unfold storage for BLOB affinity. -/
theorem Value.store_blob (value : Value) : Value.store .blob value = value := by rfl

/-- For every integer, storing it in a column with INTEGER affinity keeps it unchanged.
Proof sketch: the integer branch of numeric storage returns its input. -/
theorem Value.store_integer_integer (value : Int) :
    Value.store .integer (.integer value) = .integer value := by rfl

/-- For every numeric affinity and TEXT that storage leaves unchanged, numeric
conversion returns the original TEXT. Proof sketch: INTEGER and NUMERIC apply
the conversion directly. REAL also calls {name}`realRead`, which returns TEXT
only when the input is that TEXT. -/
theorem numericText_of_stored_text {affinity : Affinity} {bytes : List UInt8}
    (numeric : affinity ≠ .text ∧ affinity ≠ .blob)
    (stored : Value.store affinity (.text bytes) = .text bytes) :
    numericText bytes = .text bytes := by
  cases affinity with
  | text => exact absurd rfl numeric.1
  | blob => exact absurd rfl numeric.2
  | integer | numeric => exact stored
  | real =>
    simp only [Value.store, numericStore] at stored
    generalize numericText bytes = number at stored ⊢
    cases number <;> simp_all [realRead]

/-- Every integer changes under TEXT storage. Proof sketch: storage returns TEXT. -/
theorem Value.store_text_integer_ne (n : Int) :
    Value.store .text (.integer n) ≠ .integer n := by simp [Value.store]

/-- Every REAL changes under TEXT storage. Proof sketch: storage returns TEXT. -/
theorem Value.store_text_real_ne (bits : UInt64) :
    Value.store .text (.real bits) ≠ .real bits := by simp [Value.store]

/-- TEXT storage leaves every blob unchanged. Proof sketch: unfold storage. -/
theorem Value.store_text_blob (bytes : List UInt8) :
    Value.store .text (.blob bytes) = .blob bytes := by rfl

end Belay.Sqlite.Model
