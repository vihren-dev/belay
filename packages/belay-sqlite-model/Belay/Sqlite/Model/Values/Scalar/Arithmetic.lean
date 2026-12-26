module

public import Belay.Sqlite.Model.Values.Core.Names
public import Belay.Sqlite.Model.Values.Core.Operators
import Belay.Sqlite.Model.Values.Scalar.NumericText
import all Belay.Sqlite.Model.Values.Core.Operators
import all Belay.Sqlite.Model.Values.Scalar.NumericText

public section

set_option doc.verso true

namespace Belay.Sqlite.Model

/-- Whether an integer fits in 64 bits. -/
def fitsInt64Range (value : Int) : Bool := int64Minimum ≤ value && value ≤ int64Maximum

/-- A REAL value from a double; a NaN becomes NULL, as SQLite never stores a NaN. -/
def realValue (value : Float) : Value := if value.isNaN then .null else .real value.toBits

/-- The double of a value as {lit}`sqlite3VdbeRealValue` reads it: an integer converted,
a REAL as it is, TEXT and BLOB by {name}`atof`, NULL as zero. -/
def Value.toReal : Value → Float
  | .integer value => Float.ofInt value
  | .real bits => Float.ofBits bits
  | .text bytes | .blob bytes => (atof bytes).1
  | .null => 0

/-- The integer of a value as {lit}`sqlite3VdbeIntValue` reads it: a REAL by
{name}`realToI64`, TEXT and BLOB by {name}`atoi64`, NULL as zero. -/
def Value.toInt64 : Value → Int
  | .integer value => value
  | .real bits => realToI64 (Float.ofBits bits)
  | .text bytes | .blob bytes => (atoi64 bytes).1
  | .null => 0

/-- Whether a TEXT or BLOB operand counts as an integer in arithmetic
({lit}`computeNumericType`), with its integer when it does: the text is an integer form,
or a whole number with other text after it, that {name}`atoi64` reads. -/
def textInteger? (bytes : List UInt8) : Option Int :=
  let (_, code) := atof bytes
  let (integer, integerCode) := atoi64 bytes
  if code ≤ 0 then (if code == 0 && integerCode ≤ 1 then some integer else none)
  else if code == 1 && integerCode == 0 then some integer
  else none

/-- The integer of an operand for integer arithmetic, if it has one: an integer, or a
TEXT or BLOB that counts as one. -/
def Value.arithmeticInteger? : Value → Option Int
  | .integer value => some value
  | .text bytes | .blob bytes => textInteger? bytes
  | .null | .real _ => none


/-- The double result of an operator, as {lit}`fp_math` computes it, or NULL. A division
by zero gives NULL; the remainder converts both operands to integers, with a divisor of
{lit}`-1` read as 1. -/
def ArithmeticOperator.real (operator : ArithmeticOperator) (left right : Value) : Value :=
  let (a, b) := (left.toReal, right.toReal)
  match operator with
  | .add => realValue (a + b)
  | .subtract => realValue (a - b)
  | .multiply => realValue (a * b)
  | .divide => if b == 0 then .null else realValue (a / b)
  | .remainder =>
    let divisor := right.toInt64
    if divisor == 0 then .null
    else realValue (Float.ofInt (left.toInt64.tmod (if divisor == -1 then 1 else divisor)))

/-- The integer result of an operator on two 64-bit integers ({lit}`int_math`), or the
double result when it overflows. Division truncates toward zero; a zero divisor gives
NULL; {lit}`int64Minimum / -1` overflows; a remainder by {lit}`-1` is computed by 1. -/
def ArithmeticOperator.integer (operator : ArithmeticOperator) (left right : Value) (a b : Int) : Value :=
  let exact := fun (result : Int) => if fitsInt64Range result then Value.integer result else operator.real left right
  match operator with
  | .add => exact (a + b)
  | .subtract => exact (a - b)
  | .multiply => exact (a * b)
  | .divide => if b == 0 then .null else exact (a.tdiv b)
  | .remainder => if b == 0 then .null else .integer (a.tmod (if b == -1 then 1 else b))

/-- SQLite's value of {lit}`left operator right`: NULL when an operand is NULL, integer
arithmetic when both operands are integers or count as integers, else double
arithmetic; a NaN result is NULL. -/
def ArithmeticOperator.apply (operator : ArithmeticOperator) (left right : Value) : Value :=
  if left.isNull || right.isNull then .null
  else match left.arithmeticInteger?, right.arithmeticInteger? with
    | some a, some b => operator.integer left right a b
    | some _, none | none, some _ | none, none => operator.real left right

/-- The bytes of a value converted to TEXT: an integer in decimal, a REAL by
{name}`realText`, TEXT and BLOB bytes as they are, NULL as no bytes. -/
def Value.textBytes : Value → List UInt8
  | .integer value => (toString value).toUTF8.toList
  | .real bits => realText (Float.ofBits bits)
  | .text bytes | .blob bytes => bytes
  | .null => []

/-- The magnitude bound of {lit}`sqlite3RealSameAsInt`: {lit}`2^51`. For a nonzero double,
only an integer in the half-open interval {lit}`[-2^51, 2^51)` can count as the same as
the double; a zero double counts as the same as every integer. -/
def realSameAsIntBound : Int := 2 ^ 51

/-- Whether a double equals a 64-bit integer for {lit}`sqlite3RealSameAsInt`: it is zero,
or the integer converts to the same double and lies in
{lit}`[-realSameAsIntBound, realSameAsIntBound)`. -/
def realSameAsInt (value : Float) (integer : Int) : Bool :=
  value == 0 || ((Float.ofInt integer).toBits == value.toBits && -realSameAsIntBound ≤ integer && integer < realSameAsIntBound)

/-- The value with NUMERIC affinity forced ({lit}`sqlite3VdbeMemNumerify`): a number stays;
a TEXT or BLOB becomes an integer when its integer form reads whole, or when its double
equals an integer, else a REAL. -/
def Value.numerify : Value → Value
  | .text bytes | .blob bytes =>
    let (double, code) := atof bytes
    let (whole, wholeCode) := atoi64 bytes
    if (code == 0 || code == 1) && wholeCode ≤ 1 then .integer whole
    else if realSameAsInt double (realToI64 double) then .integer (realToI64 double)
    else realValue double
  | value@(.null) | value@(.integer _) | value@(.real _) => value

/-- SQLite's {lit}`CAST(value AS type)` for the affinity of the type
({lit}`sqlite3VdbeMemCast`): NULL stays NULL; BLOB takes {name}`Value.textBytes`, which
keeps the bytes of a BLOB; NUMERIC is {name}`Value.numerify`; INTEGER and REAL read the
value as {name}`Value.toInt64` and {name}`Value.toReal` do; TEXT takes
{name}`Value.textBytes`. -/
def castValue (affinity : Affinity) (value : Value) : Value :=
  match value with
  | .null => .null
  | .integer _ | .real _ | .text _ | .blob _ => match affinity with
    | .blob => .blob value.textBytes
    | .numeric => value.numerify
    | .integer => .integer value.toInt64
    | .real => realValue value.toReal
    | .text => .text value.textBytes

/-! Store-time affinity (ADR 0012, amendment 1, "Store-time affinity"): the value that
SQLite stores when it writes a value to a column of an affinity, as SQLite reads it
back. A port of {lit}`applyAffinity`, {lit}`applyNumericAffinity`, {lit}`alsoAnInt` and
{lit}`sqlite3VdbeIntegerAffinity` of the pinned 3.51.0 source, with the read of a REAL
column ({lit}`OP_RealAffinity`). This is not {lit}`castValue`: affinity converts only
when no information is lost, so {lit}`'abc'` stays TEXT in an INTEGER column. -/

/-- SQLite's {lit}`alsoAnInt` for text with the integer form and the double
{lit}`double`: the integer when the double is the same as its 64-bit integer
({name}`realSameAsInt`), or else when the whole text reads as a 64-bit integer
({name}`atoi64` with code 0); otherwise none. -/
def alsoAnInt (bytes : List UInt8) (double : Float) : Option Int :=
  let whole := realToI64 double
  if realSameAsInt double whole then some whole
  else match atoi64 bytes with
    | (value, 0) => some value
    | _ => none

/-- The number of SQLite's {lit}`applyNumericAffinity` with {lit}`bTryForInt` for text:
none when the text is not a well-formed number ({name}`atof` code 0 or less); for the
integer form, the integer of {name}`alsoAnInt` when there is one; for any other number,
the REAL that {name}`atof` reads, made an integer by {name}`integerAffinity` when it is
whole. -/
def textNumber (bytes : List UInt8) : Option Value :=
  let (double, code) := atof bytes
  if code ≤ 0 then none
  else match (if code == 1 then alsoAnInt bytes double else none) with
    | some whole => some (.integer whole)
    | none => some (integerAffinity double.toBits)

/-- SQLite's {lit}`applyNumericAffinity` with {lit}`bTryForInt` on TEXT: the number of
{name}`textNumber`, or the same TEXT when the text is not a number.
{assert}`numericText [97, 98, 99] = .text [97, 98, 99]`. -/
def numericText (bytes : List UInt8) : Value := (textNumber bytes).getD (.text bytes)

/-- The store of SQLite's NUMERIC and INTEGER affinity ({lit}`applyAffinity` for
{lit}`SQLITE_AFF_NUMERIC` and {lit}`SQLITE_AFF_INTEGER`, which act the same): an integer
stays; a REAL becomes an integer by {name}`integerAffinity` when it is whole; TEXT goes
through {name}`numericText`; NULL and BLOB stay. -/
def numericStore : Value → Value
  | .real bits => integerAffinity bits
  | .text bytes => numericText bytes
  | value@(.null) | value@(.integer _) | value@(.blob _) => value

/-- The value that SQLite stores for a column of the affinity, as it reads it back
(R-54378-38553, R-25142-32967, R-15334-58407, R-12079-51392, R-18885-42713,
R-03366-15091):
* BLOB keeps every value.
* TEXT makes an INTEGER or REAL into its text, with 15 significant digits for a REAL
  ({name}`Value.textBytes`); NULL, TEXT and BLOB stay.
* NUMERIC and INTEGER apply {name}`numericStore`.
* REAL applies {name}`numericStore` to a non-REAL value and then {name}`realRead`. A REAL keeps its bits, except that {lit}`-0.0` becomes {lit}`+0.0`: SQLite
  writes a whole REAL as its integer and reads the integer back as the same double,
  which for a zero is {lit}`+0.0`. Every REAL result goes through {name}`positiveZero`.

For example, {lean}`Value.store .integer (.text [49, 50])` stores {lean}`Value.integer 12`. Use
{name}`Affinity.blob` for a column without affinity: it changes no value. -/
def Value.store (affinity : Affinity) (value : Value) : Value :=
  match affinity, value with
  | .blob, value => value
  | .text, .integer _ | .text, .real _ => .text value.textBytes
  | .text, value@(.null) | .text, value@(.text _) | .text, value@(.blob _) => value
  | .numeric, value | .integer, value => numericStore value
  | .real, .real bits => .real (positiveZero bits)
  | .real, value@(.null) | .real, value@(.integer _) | .real, value@(.text _) | .real, value@(.blob _) =>
    realRead (numericStore value)

/-- SQLite's {lit}`SQLITE_AFF_FLEXNUM` for the initial population of a
compound query result. Keep a REAL's original bits, including signed
zero. For every other input apply ordinary NUMERIC affinity. -/
def Value.flexibleNumeric : Value → Value
  | .real bits => .real bits
  | v@(.integer _) | v@(.text _) | v@(.blob _) | v@(.null) => Value.store .numeric v

/-- A value is normalized for an affinity when {name}`Value.store`
with that affinity leaves the value unchanged. -/
@[expose] def Value.Normalized (affinity : Affinity) (value : Value) : Prop :=
  Value.store affinity value = value

/-- A value has an admissible representation when it is
{name}`Value.Normalized` or when the affinity is NUMERIC and the
value is a REAL with some bit pattern. Native representability is
a separate condition. -/
@[expose] def Value.Stored (affinity : Affinity) (value : Value) : Prop :=
  Value.Normalized affinity value ∨ (affinity = .numeric ∧ ∃ bits, value = .real bits)

end Belay.Sqlite.Model

/-! The exact numeric functions of ADR 0015, slice 2, from SQLite 3.51.0's {lit}`func.c`:
{lit}`round`, {lit}`floor`, {lit}`ceil`, {lit}`trunc`, {lit}`sqrt`, {lit}`pi`, {lit}`degrees`,
{lit}`radians` and {lit}`mod`. Each is an exact IEEE operation or a rounding to an integer, so
its result does not depend on the C library; each is written with the operations that the
kernel reduces ({lit}`Float` addition, multiplication, division, {lit}`sqrt`, {lit}`toInt64`,
{lit}`ofInt`) and with integer arithmetic on the bits. -/

namespace Belay.Sqlite.Model.Resolved

/-- 2^52: every double of this magnitude or more is an integer. -/
def integralBound : Float := 4503599627370496.0

/-- Whether the sign bit of a double is set, also for {lit}`-0.0`. -/
def signBit (value : Float) : Bool := value.toBits >>> 63 == 1

/-- A zero result with the sign of {lit}`value`, as the C functions give it; another result as
it is. -/
def withZeroSign (value result : Float) : Float :=
  if result == 0 then (if signBit value then -(0.0 : Float) else 0.0) else result

/-- The double truncated toward zero ({lit}`trunc`): below {name}`integralBound` by the integer
conversion, else as it is (also an infinity or NaN). A zero keeps the sign of the value. -/
def truncDouble (value : Float) : Float :=
  if value.abs < integralBound then withZeroSign value (Float.ofInt value.toInt64.toInt) else value

/-- The greatest integral double not above the value ({lit}`floor`). -/
def floorDouble (value : Float) : Float :=
  if value.abs < integralBound then
    let truncated := Float.ofInt value.toInt64.toInt
    withZeroSign value (if truncated > value then truncated - 1 else truncated)
  else value

/-- The least integral double not below the value ({lit}`ceil`). -/
def ceilDouble (value : Float) : Float :=
  if value.abs < integralBound then
    let truncated := Float.ofInt value.toInt64.toInt
    withZeroSign value (if truncated < value then truncated + 1 else truncated)
  else value

/-- The number of a value as {lit}`sqlite3_value_numeric_type` sees it: text that reads as a
number becomes that number ({name}`numericText`); none for any other value. -/
def numericArgument : Value → Option Value
  | .text bytes => match numericText bytes with
    | number@(.integer _) | number@(.real _) => some number
    | .text _ | .blob _ | .null => none
  | number@(.integer _) | number@(.real _) => some number
  | .blob _ | .null => none

/-- {lit}`floor`, {lit}`ceil` or {lit}`trunc` of a value ({lit}`ceilingFunc`): an integer stays,
a REAL is rounded by {lit}`rounding`, and any other value is NULL. -/
def roundingValue (rounding : Float → Float) (value : Value) : Value :=
  match numericArgument value with
  | some (.integer integer) => .integer integer
  | some (.real bits) => realValue (rounding (Float.ofBits bits))
  | some (.text _) | some (.blob _) | some .null | none => .null

/-- The bytes of a double by {lit}`%!.Nf` with {lit}`digits` digits after the point
({lit}`etFLOAT` with the {lit}`!` flag), without removing trailing zeros, which {name}`atof`
ignores. -/
def fixedText (digits : Nat) (value : Float) : List UInt8 :=
  let (negative, decoded, point) := decodeDouble true value (-(digits : Int))
  (if negative then [45] else []) ++ fixedDigitBytes true decoded point digits

/-- The most digits that {lit}`round` keeps after the point; more digits are clamped to it, as
{lit}`roundFunc` does. -/
def roundDigitLimit : Int := 30

/-- {lit}`round(x [, digits])` ({lit}`roundFunc`): NULL digits or a NULL value give NULL; the
digits are clamped to 0 to {name}`roundDigitLimit`; the double of the value ({lit}`sqlite3_value_double`) stays beyond
{name}`integralBound`, with no digits is truncated after adding or subtracting 0.5, and else is
written by {name}`fixedText` and read back. The result is a REAL. -/
def roundValue (value : Value) (digits : Option Value) : Value :=
  if digits.any (·.isNull) || value.isNull then .null
  else
    let count := match digits with
      | none => 0
      | some digits =>
        let count := digits.toInt64
        if count > roundDigitLimit then roundDigitLimit else if count < 0 then 0 else count
    let double := value.toReal
    if double < -integralBound || double > integralBound then realValue double
    else if count == 0 then realValue (Float.ofInt (double + (if double < 0 then -0.5 else 0.5)).toInt64.toInt)
    else realValue (atof (fixedText count.toNat double)).1

/-- The double nearest to π ({lit}`M_PI`). -/
def piDouble : Float := Float.ofBits 0x400921FB54442D18

/-- A function of one double ({lit}`math1Func`): NULL unless the value is a number or text that
reads as one; a NaN result is NULL. -/
def doubleValue (function : Float → Float) (value : Value) : Value :=
  match numericArgument value with
  | some number => realValue (function number.toReal)
  | none => .null

/-- The sign, the integer significand and the binary exponent of a finite double:
{lit}`value = significand * 2 ^ exponent`. -/
def decomposeDouble (value : Float) : Bool × Nat × Int :=
  let bits := value.toBits.toNat
  let exponent := (bits >>> 52) % 2048
  let fraction := bits % 2 ^ 52
  (bits >>> 63 == 1, if exponent == 0 then fraction else fraction + 2 ^ 52,
    if exponent == 0 then -1074 else (exponent : Int) - 1075)

/-- The double of {lit}`significand * 2 ^ exponent` with the sign, for a value that a double
represents exactly, as the remainder of {lit}`modDouble` is: a normal double, or a subnormal
one below {lit}`2^-1022`. -/
def composeDouble (negative : Bool) (significand : Nat) (exponent : Int) : Float :=
  let sign := if negative then 2 ^ 63 else 0
  if significand == 0 then Float.ofBits (UInt64.ofNat sign)
  else
    let length := Nat.log2 significand + 1
    let top := exponent + length - 1
    if top < -1022 then Float.ofBits (UInt64.ofNat (sign + significand * 2 ^ (exponent + 1074).toNat))
    else
      let mantissa := if length > 53 then significand / 2 ^ (length - 53) else significand * 2 ^ (53 - length)
      Float.ofBits (UInt64.ofNat (sign + (top + 1023).toNat * 2 ^ 52 + (mantissa - 2 ^ 52)))

/-- The exact remainder of {lit}`fmod(x, y)`: {lit}`x - n * y` for the integer {lit}`n` of
{lit}`x / y` truncated toward zero, with the sign of {lit}`x`. NaN for a zero divisor, an infinite
dividend or a NaN; {lit}`x` for an infinite divisor and for {lit}`|x| < |y|`. -/
def modDouble (x y : Float) : Float :=
  if x.isNaN || y.isNaN || x.isInf || y == 0 then 0.0 / 0.0
  else if y.isInf || x == 0 then x
  else
    let (negative, xSignificand, xExponent) := decomposeDouble x
    let (_, ySignificand, yExponent) := decomposeDouble y
    let lowest := min xExponent yExponent
    let dividend := xSignificand * 2 ^ (xExponent - lowest).toNat
    let divisor := ySignificand * 2 ^ (yExponent - lowest).toNat
    composeDouble negative (dividend % divisor) lowest

/-- {lit}`mod(x, y)` ({lit}`math2Func` with {lit}`fmod`): NULL unless both are numbers or text that
reads as one; else the REAL of {name}`modDouble` of their doubles, NULL for a NaN. -/
def modValue (x y : Value) : Value :=
  match numericArgument x, numericArgument y with
  | some x, some y => realValue (modDouble x.toReal y.toReal)
  | some _, none | none, some _ | none, none => .null

end Belay.Sqlite.Model.Resolved
