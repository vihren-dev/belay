module

public import Belay.Sqlite.Model.Values.Core.Names
public import Belay.Sqlite.Model.Values.Scalar.Text
import Belay.Sqlite.Model.Values.Scalar.Arithmetic
import Belay.Sqlite.Model.Values.Scalar.NumericText

public section

set_option doc.verso true

namespace Belay.Sqlite.Model

/-- The value of a numeric literal's text: an integer, a REAL value that the first
scope does not model, or a hexadecimal literal too large for 64 bits. -/
inductive NumericValue where
  /-- A signed 64-bit integer. -/
  | integer (value : Int)
  /-- A REAL value. -/
  | real
  /-- More than 16 hexadecimal digits: {lit}`hex literal too big: %s`. -/
  | hexTooBig
  deriving Repr, DecidableEq

/-- The value of a hexadecimal digit, or {lean}`(none : Option Nat)`. -/
def hexDigit (c : Char) : Option Nat :=
  if '0' ≤ c ∧ c ≤ '9' then some (c.toNat - '0'.toNat)
  else if 'a' ≤ c ∧ c ≤ 'f' then some (c.toNat - 'a'.toNat + 10)
  else if 'A' ≤ c ∧ c ≤ 'F' then some (c.toNat - 'A'.toNat + 10)
  else none

/-- The value of digits in a base, or {lean}`(none : Option Nat)` for an
empty list or a character that is not a digit of that base. -/
def digitsValue (base : Nat) (digits : List Char) : Option Nat :=
  if digits.isEmpty then none else
  digits.foldl (fun result c => do
    let value ← result
    let digit ← hexDigit c
    if digit < base then some (value * base + digit) else none) (some 0)

/-- Whether an integer is in SQLite's signed 64-bit range. -/
def fitsInt64 (value : Int) : Bool := decide (-(2 ^ 63 : Int) ≤ value ∧ value < 2 ^ 63)

/-- A decimal integer times the sign, when it fits in 64 bits; REAL for a larger
integer or for any other numeric text. -/
def decimalNumericValue (chars : List Char) (sign : Int) : NumericValue :=
  match digitsValue 10 chars with
  | some value => if fitsInt64 (sign * value) then .integer (sign * value) else .real
  | none => .real

/-- SQLite's value of a numeric literal token, negated when {lit}`negated` is
true. Underscore separators are removed first. A literal with 1 to 16 hexadecimal
digits after {lit}`0x` is the 64-bit two's-complement integer of those bits; more
digits are {name}`NumericValue.hexTooBig`. A decimal integer is an integer when
it fits in 64 bits after negation, so {lit}`-9223372036854775808` is an integer;
otherwise it is REAL. A literal with a decimal point or an exponent is REAL. -/
def numericValue (text : String) (negated : Bool) : NumericValue :=
  let chars := text.toList.filter (· ≠ '_')
  let sign : Int := if negated then -1 else 1
  match chars with
  | '0' :: x :: hex =>
    if x = 'x' ∨ x = 'X' then
      if hex.length > 16 then .hexTooBig else
      match digitsValue 16 hex with
      | some bits =>
        let signed : Int := if bits ≥ 2 ^ 63 then bits - 2 ^ 64 else bits
        if fitsInt64 (sign * signed) then .integer (sign * signed) else .real
      | none => .real
    else decimalNumericValue chars sign
  | _ => decimalNumericValue chars sign

/-- The text of SQLite's {lit}`hex literal too big` error: the literal as written, after
a minus sign when it is negated ({lit}`codeInteger`). -/
def hexErrorText (text : String) (negated : Bool) : String := (if negated then "-" else "") ++ text

/-- Whether literal characters, without separators, start with {lit}`0x` or {lit}`0X`. -/
def startsHex (chars : List Char) : Bool := chars.take 2 == ['0', 'x'] || chars.take 2 == ['0', 'X']

/-- The REAL value of a numeric literal's characters without separators
({lit}`codeReal`): {name}`atof` of the text, negated when {lit}`negated` is true. -/
def realLiteral (chars : List Char) (negated : Bool) : Value :=
  let value := (atof (String.ofList chars).toUTF8.toList).1
  realValue (if negated then -value else value)

/-- The integer of a numeric value, if it is one. -/
def NumericValue.integer? : NumericValue → Option Int
  | .integer value => some value
  | .real | .hexTooBig => none

namespace LiteralData

/-- Check SQLite's signed 64-bit range for literals and stored comparison keys.
{assert}`boundedInteger 0 = true`; the upper bound itself is excluded. -/
def boundedInteger (value : Int) : Bool := decide (-(2 ^ 63 : Int) ≤ value ∧ value < 2 ^ 63)

end LiteralData

/-- Read a numeric default using SQLite's literal-value path. Decimal text that
is not an in-range unsigned integer keeps its spelling under TEXT affinity.
An oversized hexadecimal token stays text, while unary minus converts that text
to zero. Negating the hexadecimal minimum integer produces a REAL value.
Separators are removed as the parser does. For example,
{lean}`readNumericDefault .text "1.50" false` reads the spelling {lit}`1.50`
for a TEXT column.
INSERT expressions use query literal evaluation. -/
def readNumericDefault (affinity : Affinity) (token : String) (negated : Bool) : Value :=
  let text := String.ofList (token.toList.filter (· ≠ '_'))
  let value := match numericValue text false with
    | .integer integer =>
      if negated then
        if integer == -(2 ^ 63 : Int) then realValue 9223372036854775808.0
        else .integer (-integer)
      else .integer integer
    | .hexTooBig => if negated then .integer 0 else .text text.toUTF8.toList
    | .real =>
      let bytes := ((if negated then "-" else "") ++ text).toUTF8.toList
      if affinity == .blob then
        if text.toList.any (fun c => c == '.' || c == 'e' || c == 'E') then realLiteral text.toList negated
        else numericText bytes
      else .text bytes
  Value.store affinity value

end Belay.Sqlite.Model

/-! What the scalar functions of ADR 0015 share: why a function gives no value, and the text
of an argument as a C function reads it. -/

namespace Belay.Sqlite.Model.Resolved

/-- Why a scalar function gives no value. -/
inductive FunctionFailure where
  /-- SQLite fails the statement while it runs, for example {lit}`integer overflow` of
  {lit}`abs`. -/
  | error
  /-- The model does not describe the value, for example a {lit}`zeroblob` larger than
  {lit}`zeroblobLimit`. -/
  | unmodeled
  deriving Repr, DecidableEq

/-- The text of a value as a function sees it ({lit}`sqlite3_value_text`): none for NULL, else
the bytes of {lit}`Value.textBytes` before the first NUL, as a C string. -/
def cText? : Value → Option (List UInt8)
  | .null => none
  | value@(.integer _) | value@(.real _) | value@(.text _) | value@(.blob _) => some (bytesBeforeNul value.textBytes)

/-- The number of UTF-8 characters of text before its first NUL byte, as SQLite counts them
by lead bytes: each byte that is not a continuation byte ({lit}`0x80` to {lit}`0xBF`) starts a
character. For example, {lean}`utf8Length "hé".toUTF8.toList = 2`. -/
def utf8Length (bytes : List UInt8) : Nat :=
  ((bytesBeforeNul bytes).filter fun byte => byte &&& 0xC0 != 0x80).length

/-- The largest {lit}`zeroblob` that the model computes: 4096 bytes. A larger one is
{name}`FunctionFailure.unmodeled`, so that a proof never builds a long list. -/
def zeroblobLimit : Int := 4096

/-- The longest {lit}`LIKE` or {lit}`GLOB` pattern in bytes ({lit}`SQLITE_LIMIT_LIKE_PATTERN_LENGTH`,
50000 by default); a longer one fails with {lit}`LIKE or GLOB pattern too complex`. -/
def likePatternLimit : Nat := 50000

/-- The result of {lit}`likeFunc` ({lit}`like` and {lit}`glob`): a pattern longer than
{name}`likePatternLimit` fails; with an escape argument, NULL gives NULL, and an escape that is
not one character fails, else the escape replaces {lit}`%` or {lit}`_` when it is one of them;
then NULL when the pattern or the string is NULL, else 1 or 0 by {name}`patternMatches`. -/
def likeResult (dialect : PatternDialect) (pattern string : Value) (escape : Option Value) :
    Except FunctionFailure Value :=
  if likePatternLimit < pattern.textBytes.length then .error .error
  else
    let chosen : Except FunctionFailure (Option (PatternDialect × UInt32)) := match escape with
      | none => .ok (some (dialect, dialect.matchSet))
      | some value => match cText? value with
        | none => .ok none
        | some bytes =>
          if (bytes.filter fun byte => byte &&& 0xC0 != 0x80).length != 1 then .error .error
          else
            let character := (utf8Read bytes).1
            .ok (some ({ dialect with
              matchAll := if character == dialect.matchAll then 0 else dialect.matchAll,
              matchOne := if character == dialect.matchOne then 0 else dialect.matchOne }, character))
    chosen.map fun
      | none => .null
      | some (dialect, character) => match cText? pattern, cText? string with
        | some pattern, some string => .integer (if patternMatches dialect character pattern string then 1 else 0)
        | none, _ | some _, none => .null

/-- The text of the storage class of a value, as {lit}`typeof` gives it. -/
def typeName : Value → List UInt8
  | .integer _ => "integer".toUTF8.toList
  | .real _ => "real".toUTF8.toList
  | .text _ => "text".toUTF8.toList
  | .blob _ => "blob".toUTF8.toList
  | .null => "null".toUTF8.toList

/-- The best of the arguments of scalar {lit}`min` or {lit}`max` ({lit}`minmaxFunc`): NULL when an
argument is NULL; else, from the first argument on, each argument replaces the best one when
{lit}`replaces` holds for the best one and the argument. -/
def bestArgument (replaces : Value → Value → Bool) : Value → List Value → Value
  | best, [] => best
  | best, argument :: rest =>
    if argument.isNull then .null else bestArgument replaces (if replaces best argument then argument else best) rest

/-! {lit}`quote` and {lit}`unistr_quote` (ADR 0015, slice 1): SQLite 3.51.0's {lit}`sqlite3QuoteValue`,
which writes a value as an SQL literal with the printf conversions {lit}`%!0.15g`,
{lit}`%!0.20e`, {lit}`%lld` and {lit}`%Q` or {lit}`%#Q`. -/

/-- The text of an infinity under the {lit}`0` flag of printf: {lit}`9.0e+999`, with a minus sign
for negative infinity, as {lit}`sqlite3FpDecode` gives it the digit 9 and the point 1000. -/
def infinityText (negative : Bool) : List UInt8 :=
  (if negative then [45] else []) ++ "9.0e+999".toUTF8.toList

/-- A double by {lit}`%!0.Pe` ({lit}`etEXP` with the {lit}`!` and {lit}`0` flags): one digit, the
point, {lit}`precision` digits with the trailing zeros removed ({lit}`flag_rtz` under {lit}`!`), and the
exponent. -/
def exponentText (precision : Nat) (value : Float) : List UInt8 :=
  if value.isInf then infinityText (value < 0)
  else
    let (negative, digits, point) := decodeDouble true value (precision + 1)
    (if negative then [45] else []) ++ trimGeneralFraction true (fixedDigitBytes true digits 1 precision) ++
      exponentSuffixBytes (point - 1)

/-- A REAL as {lit}`quote` writes it: {lit}`%!0.15g` when that text reads back as the same double,
else {lit}`%!0.20e`. For example, 0.1 is {lit}`0.1` and 1/3 is {lit}`3.333333333333333148e-01`. -/
def quoteReal (value : Float) : List UInt8 :=
  let short := if value.isInf then infinityText (value < 0) else formatGeneral 15 true value
  if (atof short).1 != value then exponentText 20 value else short

/-- Text as {lit}`%Q` writes it, with single quotes doubled and around the text; with
{lit}`escape` ({lit}`%#Q`) and a control character ({lit}`0x00` to {lit}`0x1F`) in the text, as
{lit}`unistr('...')` with each backslash doubled and each control character as {lit}`\u00XX`. -/
def quoteText (escape : Bool) (bytes : List UInt8) : List UInt8 :=
  let plain := [39] ++ bytes.flatMap (fun byte => if byte == 39 then [39, 39] else [byte]) ++ [39]
  if !escape || !bytes.any (· ≤ 0x1F) then plain
  else
    let lowerHex := fun (nibble : UInt8) => if nibble < 10 then 48 + nibble else 87 + nibble
    "unistr('".toUTF8.toList ++ bytes.flatMap (fun byte =>
      if byte == 39 then [39, 39] else if byte == 92 then [92, 92]
      else if byte ≤ 0x1F then [92, 117, 48, 48, if byte ≥ 0x10 then 49 else 48, lowerHex (byte &&& 15)]
      else [byte]) ++ [39, 41]

/-- {lit}`quote(x)`, or {lit}`unistr_quote(x)` with {lit}`escape` ({lit}`sqlite3QuoteValue`): a REAL by
{name}`quoteReal`, an integer in decimal, a BLOB as {lit}`X'..'` with upper-case digits, text by
{name}`quoteText` up to its first NUL, NULL as {lit}`NULL`. -/
def quoteValue (escape : Bool) : Value → Value
  | .real bits => .text (quoteReal (Float.ofBits bits))
  | value@(.integer _) => .text value.textBytes
  | .blob bytes => .text ([88, 39] ++ (hexValue (.blob bytes)).textBytes ++ [39])
  | .text bytes => .text (quoteText escape (bytesBeforeNul bytes))
  | .null => .text "NULL".toUTF8.toList

end Belay.Sqlite.Model.Resolved
