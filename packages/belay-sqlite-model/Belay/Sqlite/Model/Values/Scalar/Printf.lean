module

public import Belay.Sqlite.Model.Values.Scalar.Values
import Belay.Sqlite.Model.Values.Scalar.Arithmetic
import Belay.Sqlite.Model.Values.Scalar.NumericText

public section

set_option doc.verso true

/-! The number fields of SQLite's {lit}`printf` (ADR 0015, slice 6): the integer conversions
{lit}`%d`, {lit}`%i`, {lit}`%u`, {lit}`%r`, {lit}`%x`, {lit}`%X`, {lit}`%o` and {lit}`%p`, and the
double conversions {lit}`%f`, {lit}`%e`, {lit}`%E`, {lit}`%g` and {lit}`%G`, from the
{lit}`etDECIMAL`, {lit}`etRADIX`, {lit}`etORDINAL`, {lit}`etPOINTER`, {lit}`etFLOAT`, {lit}`etEXP` and
{lit}`etGENERIC` branches of {lit}`sqlite3_str_vappendf` in SQLite 3.51.0. -/

namespace Belay.Sqlite.Model.Resolved

/-- The flags, width and precision of one {lit}`printf` field. -/
structure PrintfSpec where
  /-- The {lit}`-` flag, or a negative {lit}`*` width: pad on the right. -/
  leftJustify : Bool := false
  /-- The {lit}`+` or space flag: the byte before a number that is not negative, or 0. -/
  signFlag : UInt8 := 0
  /-- The {lit}`#` flag. -/
  alternate : Bool := false
  /-- The {lit}`!` flag. -/
  bang : Bool := false
  /-- The {lit}`0` flag. -/
  zeroPad : Bool := false
  /-- The {lit}`,` flag: commas between groups of three digits. -/
  thousands : Bool := false
  /-- The field width in bytes. -/
  width : Nat := 0
  /-- The precision, or none when the field has none. -/
  precision : Option Nat := none
  deriving Repr

/-- The form of an integer conversion: its base, whether it reads a signed value, whether its
digits are capital letters, whether it adds an English ordinal suffix ({lit}`%r`), its
{lit}`#` prefix, and whether the {lit}`,` flag applies. -/
structure IntegerForm where
  /-- The base of the digits. -/
  base : Nat
  /-- Whether the value is signed ({lit}`FLAG_SIGNED`). -/
  signed : Bool
  /-- Whether the digits above 9 are capital letters. -/
  upper : Bool
  /-- Whether the conversion is {lit}`%r`. -/
  ordinal : Bool
  /-- The prefix of the {lit}`#` flag: {lit}`0x`, {lit}`0X` or {lit}`0`. -/
  altPrefix : List UInt8
  /-- Whether the {lit}`,` flag applies (decimal conversions only). -/
  grouped : Bool

/-- The digits of a natural number in a base, most significant first. -/
def baseDigits (form : IntegerForm) (value : Nat) : List UInt8 :=
  (Nat.toDigits form.base value).map fun char =>
    let byte := char.toNat.toUInt8
    if form.upper && 97 ≤ byte then byte - 32 else byte

/-- The suffix of {lit}`%r`: {lit}`st`, {lit}`nd` and {lit}`rd` after 1, 2 and 3 except in the
teens, else {lit}`th`. -/
def ordinalSuffix (value : Nat) : List UInt8 :=
  let last := value % 10
  if last ≥ 4 || last == 0 || value / 10 % 10 == 1 then [116, 104]
  else if last == 1 then [115, 116] else if last == 2 then [110, 100] else [114, 100]

/-- Bytes with a comma before each group of three from the right, as the {lit}`,` flag writes
the digits of an integer. -/
def groupThousands (bytes : List UInt8) : List UInt8 :=
  let length := bytes.length
  bytes.zipIdx.flatMap fun (byte, index) =>
    if index > 0 && (length - index) % 3 == 0 then [44, byte] else [byte]

/-- An integer field ({lit}`etDECIMAL`, {lit}`etRADIX`, {lit}`etORDINAL`): the magnitude, or the
64-bit pattern of an unsigned conversion; the sign of a negative signed value, else the sign
flag of a signed one; with the {lit}`0` flag the precision grows to the width less the sign;
zeros up to the precision; the commas; then the sign and the {lit}`#` prefix of a value that
is not zero. -/
def integerField (spec : PrintfSpec) (form : IntegerForm) (value : Int) : List UInt8 :=
  let (magnitude, sign) : Nat × List UInt8 :=
    if form.signed then
      (if value < 0 then (value.natAbs, [45]) else (value.toNat, if spec.signFlag == 0 then [] else [spec.signFlag]))
    else ((value % 2 ^ 64).toNat, [])
  let precision : Int := match spec.precision with
    | some precision => precision
    | none => -1
  let precision := if spec.zeroPad && precision < (spec.width : Int) - sign.length then (spec.width : Int) - sign.length
    else precision
  let body := baseDigits form magnitude ++ (if form.ordinal then ordinalSuffix magnitude else [])
  let body := List.replicate (precision - body.length).toNat 48 ++ body
  let body := if spec.thousands && form.grouped then groupThousands body else body
  (if spec.alternate && magnitude != 0 then form.altPrefix else []) ++ sign ++ body

/-- The form of a double conversion. -/
inductive DoubleForm where
  /-- {lit}`%f`. -/
  | fixed
  /-- {lit}`%e` or {lit}`%E`. -/
  | exponent
  /-- {lit}`%g` or {lit}`%G`. -/
  | general
  deriving DecidableEq

/-- The digits before the point of a fixed form: one zero for a value below 1, else the digit
at each place, zero past the decoded digits, with a comma under the {lit}`,` flag before each
group of three places. -/
def wholePart (thousands : Bool) (digits : List Nat) (places : Int) : List UInt8 :=
  if places < 0 then [48]
  else (List.range (places.toNat + 1)).flatMap fun index =>
    let left := places.toNat - index
    digitByte (digits.getD index 0) :: (if thousands && left % 3 == 0 && left > 1 then [44] else [])

/-- The text of a finite double or an infinity under the {lit}`0` flag, after the sign
({lit}`etFLOAT`, {lit}`etEXP` and {lit}`etGENERIC` once {lit}`sqlite3FpDecode` gave the digits and
the point): {lit}`%g` picks the exponent or the fixed form and removes trailing zeros. -/
def doubleDigits (spec : PrintfSpec) (form : DoubleForm) (upper : Bool) (precision : Nat) (digits : List Nat)
    (point : Int) : List UInt8 :=
  let exponent := point - 1
  let (form, precision, trim) := match form with
    | .general =>
      let precision := precision - 1
      if exponent < -4 || exponent > precision then (DoubleForm.exponent, precision, !spec.alternate)
      else (DoubleForm.fixed, (precision - exponent).toNat, !spec.alternate)
    | .fixed => (DoubleForm.fixed, precision, spec.bang)
    | .exponent => (DoubleForm.exponent, precision, spec.bang)
  let places := if form == .exponent then 0 else exponent
  let used := if places < 0 then 0 else places.toNat + 1
  let point := precision > 0 || spec.alternate || spec.bang
  let zeros := if places < 0 then min precision (-places - 1).toNat else 0
  let fraction := List.replicate zeros 48 ++
    (List.range (precision - zeros)).map fun index => digitByte (digits.getD (used + index) 0)
  let text := wholePart spec.thousands digits places ++ (if point then 46 :: fraction else [])
  let text := if trim && point then
      let trimmed := (text.reverse.dropWhile (· == 48)).reverse
      if trimmed.getLast? == some 46 then (if spec.bang then trimmed ++ [48] else trimmed.dropLast) else trimmed
    else text
  if form == .exponent then
    let magnitude := exponent.natAbs
    text ++ [if upper then 69 else 101, if exponent < 0 then 45 else 43] ++
      (if magnitude ≥ 100 then [digitByte (magnitude / 100)] else []) ++
      [digitByte (magnitude % 100 / 10), digitByte (magnitude % 10)]
  else text

/-- A double field: the default precision 6, at least 1 for {lit}`%g`; NaN as {lit}`NaN`, or
{lit}`null` under the {lit}`0` flag; an infinity as {lit}`Inf` with its sign or the sign flag, or
under the {lit}`0` flag as the digit 9 at the 1000th place; else the decoded digits
({name}`decodeDouble` with SQLite's rounding place), the sign ({lit}`-` but not for a zero
{lit}`%#f`, else the sign flag) and {name}`doubleDigits`; with the {lit}`0` flag and no {lit}`-`,
zeros after the sign up to the width. -/
def doubleField (spec : PrintfSpec) (form : DoubleForm) (upper : Bool) (value : Float) : List UInt8 :=
  let precision := spec.precision.getD 6
  let precision := if form == .general && precision == 0 then 1 else precision
  let round : Int := match form with
    | .fixed => -(precision : Int)
    | .general => precision
    | .exponent => precision + 1
  let flagSign : List UInt8 := if spec.signFlag == 0 then [] else [spec.signFlag]
  if value.isNaN then if spec.zeroPad then "null".toUTF8.toList else "NaN".toUTF8.toList
  else if value.isInf && !spec.zeroPad then (if value < 0 then [45] else flagSign) ++ "Inf".toUTF8.toList
  else
    let (negative, digits, point) :=
      if value.isInf then (decide (value < 0), [9], (1000 : Int)) else decodeDouble spec.bang value round
    let sign : List UInt8 := if negative then
        (if spec.alternate && spec.signFlag == 0 && form == .fixed && point ≤ round then [] else [45])
      else flagSign
    let text := sign ++ doubleDigits spec form upper precision digits point
    if spec.zeroPad && !spec.leftJustify && text.length < spec.width then
      sign ++ List.replicate (spec.width - text.length) 48 ++ text.drop sign.length
    else text

/-! The text fields of SQLite's {lit}`printf` (ADR 0015, slice 6): {lit}`%s` and {lit}`%z`,
{lit}`%c`, and the quoting conversions {lit}`%q`, {lit}`%Q` and {lit}`%w`, from the
{lit}`etSTRING`, {lit}`etCHARX` and {lit}`etESCAPE_*` branches of {lit}`sqlite3_str_vappendf` in
SQLite 3.51.0, and the padding of a field to its width. -/

/-- Whether a byte continues a UTF-8 character ({lit}`0x80` to {lit}`0xBF`). -/
def isContinuation (byte : UInt8) : Bool := byte &&& 0xc0 == 0x80

/-- The number of bytes of the first {lit}`count` characters ({lit}`SQLITE_SKIP_UTF8`): a byte
from {lit}`0xC0` takes the continuation bytes after it, and any other byte is one character. -/
def utf8PrefixLength : Nat → List UInt8 → Nat
  | 0, _ | _, [] => 0
  | count + 1, byte :: rest =>
    if byte ≥ 0xc0 then
      let tail := rest.takeWhile isContinuation
      1 + tail.length + utf8PrefixLength count (rest.drop tail.length)
    else 1 + utf8PrefixLength count rest

/-- The width of a field of {lit}`bytes` under the {lit}`!` flag ({lit}`adjust_width_for_utf8`): a
positive width grows by one for each continuation byte, so it counts characters. -/
def utf8Width (bang : Bool) (width : Int) (bytes : List UInt8) : Int :=
  if bang && width > 0 then width + (bytes.filter isContinuation).length else width

/-- A field padded with spaces to its width in bytes: on the left, or on the right under the
{lit}`-` flag. -/
def padField (leftJustify : Bool) (width : Int) (bytes : List UInt8) : List UInt8 :=
  let spaces := List.replicate (width - bytes.length).toNat 32
  if leftJustify then bytes ++ spaces else spaces ++ bytes

/-- A {lit}`%s` field: the text of the argument ({lit}`""` for NULL or a missing argument), cut
to the precision in bytes, or in characters under the {lit}`!` flag, and padded. -/
def stringField (spec : PrintfSpec) (text : Option (List UInt8)) : List UInt8 :=
  let bytes := text.getD []
  let body := match spec.precision with
    | some precision => bytes.take (if spec.bang then utf8PrefixLength precision bytes else precision)
    | none => bytes
  padField spec.leftJustify (utf8Width spec.bang spec.width body) body

/-- A {lit}`%c` field: the first character of the argument's text (a NUL byte for NULL or empty
text), repeated {lit}`precision` times; with a repeat, the width less the extra copies is
padded on the left before them, else after the last copy; the width counts characters. -/
def charField (spec : PrintfSpec) (text : Option (List UInt8)) : List UInt8 :=
  let char := match text.getD [] with
    | [] => [0]
    | first :: rest => first :: (if first &&& 0xc0 == 0xc0 then (rest.takeWhile isContinuation).take 3 else [])
  let precision := spec.precision.getD 0
  let (before, width) : List UInt8 × Int :=
    if precision > 1 then
      let width : Int := (spec.width : Int) - (precision - 1)
      let copies := (List.replicate (precision - 1) char).flatten
      if width > 1 && !spec.leftJustify then (List.replicate (width - 1).toNat 32 ++ copies, 0) else (copies, width)
    else ([], spec.width)
  before ++ padField spec.leftJustify (utf8Width Bool.true width char) char

/-- The bytes of a quoting conversion before its precision ends ({lit}`etESCAPE_q`): up to
{lit}`limit` bytes, or characters under the {lit}`!` flag. -/
def escapedInput (bang : Bool) (limit : Option Nat) (bytes : List UInt8) : List UInt8 :=
  match limit with
  | none => bytes
  | some limit => bytes.take (if bang then utf8PrefixLength limit bytes else limit)

/-- The escaped body of a quoting conversion: the quote byte doubled, and under the {lit}`#`
form a backslash doubled and a control byte as {lit}`\u00XX`. -/
def escapeBody (quote : UInt8) (backslashes : Bool) (bytes : List UInt8) : List UInt8 :=
  bytes.flatMap fun byte =>
    if byte == quote then [byte, byte]
    else if backslashes && byte == 92 then [92, 92]
    else if backslashes && byte ≤ 0x1f then
      [92, 117, 48, 48, if byte ≥ 0x10 then 49 else 48, "0123456789abcdef".toUTF8.toList.getD (byte % 16).toNat 48]
    else [byte]

/-- A quoting field ({lit}`%q`, {lit}`%Q` when {lit}`quoted`, {lit}`%w` when {lit}`identifier`): a
NULL argument is {lit}`NULL` for {lit}`%Q` and {lit}`(NULL)` otherwise, unquoted; {lit}`%q` and
{lit}`%Q` double single quotes, {lit}`%w` double quotes; {lit}`%Q` adds single quotes around the
text; the {lit}`#` flag of {lit}`%q`, and of {lit}`%Q` when the text has a control byte, also
escapes backslashes and control bytes, {lit}`%#Q` then writing {lit}`unistr('...')`. -/
def escapeField (spec : PrintfSpec) (quoted identifier : Bool) (text : Option (List UInt8)) : List UInt8 :=
  let quote : UInt8 := if identifier then 34 else 39
  let (bytes, wrap) := match text with
    | some bytes => (escapedInput spec.bang spec.precision bytes, quoted)
    | none => (escapedInput spec.bang spec.precision ((if quoted then "NULL" else "(NULL)").toUTF8.toList), Bool.false)
  let controls := bytes.any (· ≤ 0x1f)
  let backslashes := spec.alternate && !identifier && (controls || !quoted)
  let body := escapeBody quote backslashes bytes
  let body := if !wrap then body
    else if backslashes then "unistr('".toUTF8.toList ++ body ++ [39, 41] else [39] ++ body ++ [39]
  padField spec.leftJustify (utf8Width spec.bang spec.width body) body

/-! The SQL functions {lit}`printf` and {lit}`format` (ADR 0015, slice 6): SQLite 3.51.0's
{lit}`printfFunc`, which runs {lit}`sqlite3_str_vappendf` over the format text with the other
arguments as the values of its fields ({lit}`SQLITE_PRINTF_SQLFUNC`). A field reads the next
argument, or 0, 0.0 or no text when the arguments are used up. An unknown conversion, and the
internal conversions {lit}`%T` and {lit}`%S`, end the output. -/

/-- The largest width or precision that the model writes: 100000. A larger one is
{name}`FunctionFailure.unmodeled`, so that a proof never builds a long list. -/
def printfFieldLimit : Nat := 100000

/-- The next argument as an integer ({lit}`getIntArg`: {lit}`sqlite3_value_int64`, 0 when none
is left), and the arguments after it. -/
def nextInteger : List Value → Int × List Value
  | [] => (0, [])
  | value :: rest => (value.toInt64, rest)

/-- An integer as the C {lit}`int` that {lit}`(int)getIntArg(...)` gives: its low 32 bits, signed. -/
def toInt32 (value : Int) : Int :=
  let low := value % 2 ^ 32
  if low ≥ 2 ^ 31 then low - 2 ^ 32 else low

/-- The decimal digits from {lit}`position`: their value modulo 2^32 as {lit}`unsigned`
accumulates it, and the position after them. -/
def readDigits (format : Array UInt8) : Nat → Nat → Nat → Nat × Nat
  | 0, position, value => (value, position)
  | fuel + 1, position, value =>
    let byte := format.getD position 0
    if 48 ≤ byte && byte ≤ 57 then readDigits format fuel (position + 1) ((value * 10 + (byte - 48).toNat) % 2 ^ 32)
    else (value, position)

/-- The flags, width and precision of a field from {lit}`position` (the flag loop of
{lit}`sqlite3_str_vappendf`): the field, its conversion byte (0 at the end of the format), the
position of that byte, and the arguments after those that {lit}`*` read. -/
def parseField (format : Array UInt8) : Nat → Nat → PrintfSpec → List Value → PrintfSpec × UInt8 × Nat × List Value
  | 0, position, spec, arguments => (spec, 0, position, arguments)
  | fuel + 1, position, spec, arguments =>
    let byte := format.getD position 0
    let next := fun (spec : PrintfSpec) => parseField format fuel (position + 1) spec arguments
    if byte == 45 then next { spec with leftJustify := Bool.true }
    else if byte == 43 || byte == 32 then next { spec with signFlag := byte }
    else if byte == 35 then next { spec with alternate := Bool.true }
    else if byte == 33 then next { spec with bang := Bool.true }
    else if byte == 48 then next { spec with zeroPad := Bool.true }
    else if byte == 44 then next { spec with thousands := Bool.true }
    else if byte == 108 then
      let position := if format.getD (position + 1) 0 == 108 then position + 2 else position + 1
      (spec, format.getD position 0, position, arguments)
    else if 49 ≤ byte && byte ≤ 57 then
      let (width, after) := readDigits format format.size position 0
      let spec := { spec with width := width % 2 ^ 31 }
      let following := format.getD after 0
      if following != 46 && following != 108 then (spec, following, after, arguments)
      else parseField format fuel after spec arguments
    else if byte == 42 then
      let (value, arguments) := nextInteger arguments
      let width := toInt32 value
      let spec := if width < 0 then
          { spec with leftJustify := Bool.true, width := if width ≥ -2147483647 then (-width).toNat else 0 }
        else { spec with width := width.toNat }
      let following := format.getD (position + 1) 0
      if following != 46 && following != 108 then (spec, following, position + 1, arguments)
      else parseField format fuel (position + 1) spec arguments
    else if byte == 46 then
      let (spec, after, arguments) :=
        if format.getD (position + 1) 0 == 42 then
          let (value, arguments) := nextInteger arguments
          let precision := toInt32 value
          ({ spec with precision := if precision ≥ 0 then some precision.toNat
              else if precision ≥ -2147483647 then some (-precision).toNat else none }, position + 2, arguments)
        else
          let (precision, after) := readDigits format format.size (position + 1) 0
          ({ spec with precision := some (precision % 2 ^ 31) }, after, arguments)
      let following := format.getD after 0
      if following == 108 then parseField format fuel after spec arguments else (spec, following, after, arguments)
    else (spec, byte, position, arguments)

/-- The text of one field of conversion {lit}`conversion` over the next argument, with the
arguments after it, or none for a conversion that ends the output. -/
def fieldText (spec : PrintfSpec) (conversion : UInt8) (arguments : List Value) : Option (List UInt8 × List Value) :=
  let (argument, rest) : Option Value × List Value := match arguments with
    | [] => (none, [])
    | value :: rest => (some value, rest)
  let integer := (argument.map Value.toInt64).getD 0
  let double := (argument.map Value.toReal).getD 0
  let text := argument.bind cText?
  let number := fun (form : IntegerForm) =>
    some (padField spec.leftJustify spec.width (integerField spec form integer), rest)
  let real := fun (form : DoubleForm) (upper : Bool) =>
    some (padField spec.leftJustify spec.width (doubleField spec form upper double), rest)
  match conversion.toNat with
  | 100 | 105 => number ⟨10, Bool.true, Bool.false, Bool.false, [], Bool.true⟩
  | 117 => number ⟨10, Bool.false, Bool.false, Bool.false, [], Bool.true⟩
  | 114 => number ⟨10, Bool.true, Bool.false, Bool.true, [], Bool.false⟩
  | 120 => number ⟨16, Bool.false, Bool.false, Bool.false, [48, 120], Bool.false⟩
  | 88 => number ⟨16, Bool.false, Bool.true, Bool.false, [48, 88], Bool.false⟩
  | 111 => number ⟨8, Bool.false, Bool.false, Bool.false, [48], Bool.false⟩
  | 112 => number ⟨16, Bool.false, Bool.true, Bool.false, [48, 120], Bool.false⟩
  | 102 => real .fixed Bool.false
  | 101 => real .exponent Bool.false
  | 69 => real .exponent Bool.true
  | 103 => real .general Bool.false
  | 71 => real .general Bool.true
  | 115 | 122 => some (stringField spec text, rest)
  | 99 => some (charField spec text, rest)
  | 113 => some (escapeField spec Bool.false Bool.false text, rest)
  | 81 => some (escapeField spec Bool.true Bool.false text, rest)
  | 119 => some (escapeField spec Bool.false Bool.true text, rest)
  | 37 => some (padField spec.leftJustify spec.width [37], arguments)
  | 110 => some ([], arguments)
  | _ => none

/-- The output of the format from {lit}`position` ({lit}`sqlite3_str_vappendf`): the bytes up to
the next {lit}`%`, a lone {lit}`%` at the end as itself, then each field; a width or precision
above {name}`printfFieldLimit` is {name}`FunctionFailure.unmodeled`. -/
def printfFrom (format : Array UInt8) : Nat → Nat → List Value → Except FunctionFailure (List UInt8)
  | 0, _, _ => .ok []
  | fuel + 1, position, arguments =>
    if position ≥ format.size then .ok []
    else if format.getD position 0 != 37 then
      (printfFrom format fuel (position + 1) arguments).map (format.getD position 0 :: ·)
    else if position + 1 ≥ format.size then .ok [37]
    else
      let (spec, conversion, place, arguments) := parseField format format.size (position + 1) {} arguments
      if spec.width > printfFieldLimit || spec.precision.any (· > printfFieldLimit) then .error .unmodeled
      else match fieldText spec conversion arguments with
        | none => .ok []
        | some (field, arguments) => (printfFrom format fuel (place + 1) arguments).map (field ++ ·)

/-- {lit}`printf(format, ...)` and {lit}`format(format, ...)`: NULL without arguments or for a
NULL format, else the TEXT of {name}`printfFrom` over the format's text up to its first NUL
byte. For example {lit}`printf('%5.2f|%-3d|%s', 3.14159, 7, 'x')` is {lit}`' 3.14|7  |x'`. -/
def printfValue : List Value → Except FunctionFailure Value
  | [] => .ok .null
  | format :: arguments => match cText? format with
    | none => .ok .null
    | some bytes => (printfFrom bytes.toArray (bytes.length + 1) 0 arguments).map Value.text

end Belay.Sqlite.Model.Resolved
