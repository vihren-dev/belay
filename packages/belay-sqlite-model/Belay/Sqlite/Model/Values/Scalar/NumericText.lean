module

import Belay.Sqlite.Model.Values.Core.Names

public section

set_option doc.verso true

/-! SQLite's conversions from text to numbers (ADR 0012, slice 2), ported step by step
from the pinned 3.51.0 source: {lit}`sqlite3AtoF`, {lit}`sqlite3Atoi64` and
{lit}`sqlite3RealToI64`. SQLite's text-to-REAL conversion is not correctly rounded: it
multiplies by powers of ten in double-double arithmetic (Dekker). A correctly rounded
parse can give another double, so the model follows SQLite's steps. The text is UTF-8
bytes, as SQLite stores it. The kernel evaluates {lit}`Float`, so conformance proofs
can run these conversions. -/

namespace Belay.Sqlite.Model

/-- Whether a byte is a space for SQLite ({lit}`sqlite3Isspace`): space, tab, line
feed, vertical tab, form feed or carriage return. -/
def isSpaceByte (byte : UInt8) : Bool := byte == 32 || (9 ≤ byte && byte ≤ 13)

/-- Whether a byte is an ASCII digit. -/
def isDigitByte (byte : UInt8) : Bool := 48 ≤ byte && byte ≤ 57

/-- The value of an ASCII digit byte. -/
def digitValue (byte : UInt8) : Nat := (byte - 48).toNat

/-- A double with the low 26 bits of its significand cleared: the high half of the
Dekker split. -/
def dekkerHigh (value : Float) : Float := Float.ofBits (value.toBits &&& 0xfffffffffc000000)

/-- One Dekker step ({lit}`dekkerMul2`): multiply the double-double {lit}`x` by the
double-double {lit}`(y, yy)`, keeping the error term. -/
def dekkerMul2 (x : Float × Float) (y yy : Float) : Float × Float :=
  let hx := dekkerHigh x.1
  let tx := x.1 - hx
  let hy := dekkerHigh y
  let ty := y - hy
  let p := hx * hy
  let q := hx * ty + tx * hy
  let c := p + q
  let cc := p - c + q + tx * ty
  let cc := x.1 * yy + x.2 * y + cc
  let high := c + cc
  (high, c - high + cc)

/-- Apply {lit}`dekkerMul2` with the factor {lit}`(y, yy)` while the exponent is at least
{lit}`step`, lowering it by {lit}`step` each time; the fuel bounds the steps. -/
def scaleDown (fuel step : Nat) (y yy : Float) : Float × Float → Nat → (Float × Float) × Nat
  | x, exponent => match fuel with
    | 0 => (x, exponent)
    | fuel + 1 => if step ≤ exponent then scaleDown fuel step y yy (dekkerMul2 x y yy) (exponent - step)
      else (x, exponent)

/-- The parse state of {lit}`sqlite3AtoF`: significand, decimal shift, exponent and its
sign, whether the exponent is well formed, digit count and the number kind (1 for an
integer, 2 or more with a fraction or exponent). -/
structure AtofState where
  /-- The significand, below {lit}`2^64`. -/
  significand : Nat := 0
  /-- The decimal shift from digits that the significand dropped or the fraction added. -/
  shift : Int := 0
  /-- The written exponent, read as {lit}`atofExponent` does: below the cap it takes the
  next digit, so it can reach 99999; a digit read at or above the cap sets it to the
  cap. -/
  exponent : Nat := 0
  /-- Whether the exponent is negative. -/
  negativeExponent : Bool := false
  /-- Whether an exponent, if written, has digits. -/
  exponentValid : Bool := true
  /-- The number of significand digits read. -/
  digits : Nat := 0
  /-- 1 for an integer form, 2 or more with a fraction or an exponent. -/
  kind : Nat := 1

/-- The exponent cap of {lit}`sqlite3AtoF`: an exponent digit read when the exponent is
at least the cap sets it to the cap, which keeps the exponent small. -/
def atofExponentCap : Nat := 10000

/-- The significand limit of {lit}`sqlite3AtoF`: {lit}`(LARGEST_UINT64 - 9) / 10`. -/
def atofLimit : Nat := (2 ^ 64 - 1 - 9) / 10

/-- Read integer digits into the significand; past the limit, count them as shift. -/
def atofInteger (state : AtofState) : List UInt8 → AtofState × List UInt8
  | byte :: rest =>
    if isDigitByte byte then
      if state.significand ≥ atofLimit then atofInteger { state with shift := state.shift + 1 } rest
      else atofInteger { state with significand := state.significand * 10 + digitValue byte,
                                    digits := state.digits + 1 } rest
    else (state, byte :: rest)
  | [] => (state, [])

/-- Read fraction digits; past the limit, ignore them. -/
def atofFraction (state : AtofState) : List UInt8 → AtofState × List UInt8
  | byte :: rest =>
    if isDigitByte byte then
      if state.significand < atofLimit then
        atofFraction { state with significand := state.significand * 10 + digitValue byte,
                                  shift := state.shift - 1, digits := state.digits + 1 } rest
      else atofFraction state rest
    else (state, byte :: rest)
  | [] => (state, [])

/-- Read exponent digits: below {name}`atofExponentCap` each digit is appended, and at or
above it a digit sets the exponent to the cap. -/
def atofExponent (state : AtofState) : List UInt8 → AtofState × List UInt8
  | byte :: rest =>
    if isDigitByte byte then
      atofExponent { state with exponent := if state.exponent < atofExponentCap then state.exponent * 10 + digitValue byte
                                             else atofExponentCap, exponentValid := true } rest
    else (state, byte :: rest)
  | [] => (state, [])

/-- The text after leading spaces. -/
def dropSpaces (bytes : List UInt8) : List UInt8 := bytes.dropWhile isSpaceByte

/-- The optional sign at the start of a number: {lit}`-1` after a minus, else 1, and
the text after it. -/
def readSign : List UInt8 → Int × List UInt8
  | 45 :: rest => (-1, rest)
  | 43 :: rest => (1, rest)
  | bytes => (1, bytes)

/-- The exponent part of {lit}`sqlite3AtoF`, if the text has one, then the trailing
spaces: the state after it and the text that is left. -/
def atofExponentPart (state : AtofState) : List UInt8 → AtofState × List UInt8
  | [] => (state, [])
  | marker :: rest =>
    if marker == 101 || marker == 69 then
      let state := { state with exponentValid := false, kind := state.kind + 1 }
      match rest with
      | [] => (state, [])
      | rest =>
        let (exponentSign, rest) := readSign rest
        let (state, rest) := atofExponent { state with negativeExponent := exponentSign < 0 } rest
        (state, dropSpaces rest)
    else (state, dropSpaces (marker :: rest))

/-- The parse of {lit}`sqlite3AtoF`, after leading spaces: the sign, the state and the
text that is left after trailing spaces. {lit}`none` stands for empty
text, which converts to zero. -/
def atofParse (bytes : List UInt8) : Option (Int × AtofState × List UInt8) :=
  match dropSpaces bytes with
  | [] => none
  | text =>
    let (sign, text) := readSign text
    let (state, text) := atofInteger {} text
    match text with
    | [] => some (sign, state, [])
    | 46 :: fraction =>
      let (state, text) := atofFraction { state with kind := state.kind + 1 } fraction
      some (sign, atofExponentPart state text)
    | text => some (sign, atofExponentPart state text)

/-! The computing part of SQLite's text-to-number conversions (ADR 0012, slice 2):
{lit}`sqlite3AtoF` after its parse, {lit}`sqlite3Atoi64` and {lit}`sqlite3RealToI64`,
ported from the pinned 3.51.0 source. -/

/-- A positive infinity, as SQLite gets it from {lit}`1e300*1e300`. -/
def infinity : Float := Float.ofBits 0x7FF0000000000000

/-- Scale the double-double {lit}`x` by {lit}`10^exponent` as {lit}`sqlite3AtoF` does:
steps of {lit}`10^100`, then {lit}`10^10`, then 10, each with its error term. -/
def scaleByTen (x : Float × Float) (exponent : Int) : Float × Float :=
  if exponent ≥ 0 then
    let n := exponent.toNat
    let (x, n) := scaleDown n 100 1.0e100 (-1.5902891109759918046e83) x n
    let (x, n) := scaleDown n 10 1.0e10 0 x n
    (scaleDown n 1 10 0 x n).1
  else
    let n := (-exponent).toNat
    let (x, n) := scaleDown n 100 1.0e-100 (-1.99918998026028836196e-117) x n
    let (x, n) := scaleDown n 10 1.0e-10 (-3.6432197315497741579e-27) x n
    (scaleDown n 1 1.0e-1 (-5.5511151231257827021e-18) x n).1

/-- The significand limit of the normalization in {lit}`sqlite3AtoF`:
{lit}`(LARGEST_UINT64 - 0x7ff) / 10`. Below it, a multiplication by ten keeps the
significand in 64 bits. -/
def atofNormalizeLimit : Nat := (2 ^ 64 - 1 - 0x7ff) / 10

/-- Multiply the significand by ten and lower the exponent while the exponent is
positive and the significand is below {name}`atofNormalizeLimit`; the fuel bounds the
steps. -/
def atofScaleUp : Nat → Nat → Int → Nat × Int
  | 0, s, e => (s, e)
  | fuel + 1, s, e => if e > 0 && s < atofNormalizeLimit then atofScaleUp fuel (s * 10) (e - 1) else (s, e)

/-- Divide the significand by ten and raise the exponent while the exponent is negative
and the significand ends in a zero; the fuel bounds the steps. -/
def atofTrimZeros : Nat → Nat → Int → Nat × Int
  | 0, s, e => (s, e)
  | fuel + 1, s, e => if e < 0 && s % 10 == 0 then atofTrimZeros fuel (s / 10) (e + 1) else (s, e)

/-- Normalize the significand and the decimal exponent as {lit}`sqlite3AtoF` does
before it scales: multiply by ten while the exponent is positive and the significand
stays below {name}`atofNormalizeLimit`, then divide by ten while the exponent is
negative and the significand ends in a zero. -/
def atofNormalize (significand : Nat) (exponent : Int) : Nat × Int :=
  let (s, e) := atofScaleUp exponent.natAbs significand exponent
  atofTrimZeros e.natAbs s e

/-- The double that {lit}`sqlite3AtoF` computes from a nonzero significand and a decimal
exponent: the significand as a double with its rounding error, scaled by powers of ten,
then summed. A NaN becomes a positive infinity. -/
def atofMagnitude (significand : Nat) (exponent : Int) : Float :=
  let (s, e) := atofNormalize significand exponent
  let high := (UInt64.ofNat s).toFloat
  let low : Float :=
    if high ≤ 18446744073709549568.0 then
      let rounded := high.toUInt64.toNat
      if s ≥ rounded then (UInt64.ofNat (s - rounded)).toFloat else -(UInt64.ofNat (rounded - s)).toFloat
    else 0
  let (a, b) := scaleByTen (high, low) e
  let sum := a + b
  if sum.isNaN then infinity else sum

/-- SQLite's {lit}`sqlite3AtoF` on UTF-8 text: the double, and the result code. The code
is the number kind (1 for an integer form, 2 or more otherwise) when the whole text is
a number; {lit}`-1` when a prefix with a fraction or exponent is a number; else 0. -/
def atof (bytes : List UInt8) : Float × Int :=
  match atofParse bytes with
  | none => (0, 0)
  | some (sign, state, rest) =>
    let exponent : Int := (if state.negativeExponent then -(state.exponent : Int) else state.exponent) + state.shift
    let magnitude := if state.significand == 0 then 0 else atofMagnitude state.significand exponent
    let value := if sign < 0 then -magnitude else magnitude
    let code : Int :=
      if rest.isEmpty && state.digits > 0 && state.exponentValid then state.kind
      else if state.kind ≥ 2 && (state.kind == 3 || state.exponentValid) && state.digits > 0 then -1
      else 0
    (value, code)

/-- Read decimal digits into a 64-bit accumulator that wraps as C's {lit}`u64` does;
also count the digits. -/
def atoiDigits (value count : Nat) : List UInt8 → Nat × Nat × List UInt8
  | byte :: rest =>
    if isDigitByte byte then atoiDigits ((value * 10 + digitValue byte) % 2 ^ 64) (count + 1) rest
    else (value, count, byte :: rest)
  | [] => (value, count, [])

/-- SQLite's {lit}`sqlite3Atoi64` on UTF-8 text: the integer and the result code: -1 when
no digits start the text, 0 when it fits, 1 with other text after the digits, 2 when
the number is too large, 3 for exactly {lit}`9223372036854775808` without a minus. A
number that is too large gives the limit of its sign. -/
def atoi64 (bytes : List UInt8) : Int × Int :=
  let (sign, text) := readSign (dropSpaces bytes)
  let negative := sign < 0
  let afterZeros := text.dropWhile (· == 48)
  let (u, count, rest) := atoiDigits 0 0 afterZeros
  let value : Int := if u > 2 ^ 63 - 1 then (if negative then -(2 ^ 63) else 2 ^ 63 - 1)
    else if negative then -(u : Int) else u
  let base : Int := if count == 0 && afterZeros.length == text.length then -1
    else if !(dropSpaces rest).isEmpty then 1 else 0
  if count < 19 then (value, base)
  else
    let digits := (afterZeros.take 19).map digitValue
    let pow63 := [9, 2, 2, 3, 3, 7, 2, 0, 3, 6, 8, 5, 4, 7, 7, 5, 8, 0, 8]
    let order := if count > 19 then Ordering.gt else compare digits pow63
    match order with
    | .lt => (value, base)
    | .gt => (if negative then -(2 ^ 63) else 2 ^ 63 - 1, 2)
    | .eq => if negative then (-(2 ^ 63), base) else (2 ^ 63 - 1, 3)

/-! The floating-point conversions of SQLite's own printf ({lit}`sqlite3_str_vappendf` of
the pinned 3.51.0 source) over {lit}`sqlite3FpDecode`, as bytes, and the text of a REAL
(ADR 0012, slice 2): {lit}`%!.15g`. The decoding scales the value into 64 bits in
double-double arithmetic, so it is not a correctly rounded decimal conversion; the model
follows its steps. A {lit}`CAST(x AS TEXT)` of a REAL gives this text. The date functions
use the same conversions for {lit}`%.3f` and {lit}`%.16g` ({lit}`Date/Printf.lean`). -/

/-- The decimal digits of a natural number, most significant first; {lean}`[0]` for 0. -/
def decimalDigits (value : Nat) : List Nat := (Nat.toDigits 10 value).map fun c => c.toNat - 48

/-- Repeat {name}`dekkerMul2` with one factor while {lit}`continues` holds for the high
part, and count the steps; the fuel bounds them. -/
def scaleWhile (fuel : Nat) (continues : Float → Bool) (y yy : Float) (x : Float × Float) (steps : Nat) :
    (Float × Float) × Nat :=
  match fuel with
  | 0 => (x, steps)
  | fuel + 1 => if continues x.1 then scaleWhile fuel continues y yy (dekkerMul2 x y yy) (steps + 1) else (x, steps)

/-- The bound on scaling steps: enough for every finite double. -/
def scaleFuel : Nat := 400

/-- The decimal digits and the decimal exponent of a positive finite double, as
{lit}`sqlite3FpDecode` gets them before rounding: the value scaled into the range near
{lit}`2^63` in double-double steps, then read as an unsigned 64-bit integer. The value is
the digits times {lit}`10^exponent`. -/
def fpDigits (value : Float) : List Nat × Int :=
  let large := 9.223372036854774784e18
  let (x, exponent) : (Float × Float) × Int :=
    if value > large then
      let (x, a) := scaleWhile scaleFuel (· > 9.223372036854774784e118) 1.0e-100 (-1.99918998026028836196e-117) (value, 0) 0
      let (x, b) := scaleWhile scaleFuel (· > 9.223372036854774784e28) 1.0e-10 (-3.6432197315497741579e-27) x 0
      let (x, c) := scaleWhile scaleFuel (· > large) 1.0e-1 (-5.5511151231257827021e-18) x 0
      (x, (100 * a + 10 * b + c : Nat))
    else
      let (x, a) := scaleWhile scaleFuel (· < 9.223372036854774784e-83) 1.0e100 (-1.5902891109759918046e83) (value, 0) 0
      let (x, b) := scaleWhile scaleFuel (· < 9.223372036854774784e7) 1.0e10 0 x 0
      let (x, c) := scaleWhile scaleFuel (· < 9.22337203685477478e17) 10 0 x 0
      (x, -((100 * a + 10 * b + c : Nat) : Int))
  let high := x.1.toUInt64.toNat
  let integer := if x.2 < 0 then high - (-x.2).toUInt64.toNat else high + x.2.toUInt64.toNat
  (decimalDigits integer, exponent)

/-- Add one to a list of decimal digits, most significant first: the digits and whether
a carry leaves the first digit. -/
def incrementDigits : List Nat → List Nat × Bool
  | [] => ([], true)
  | digit :: rest =>
    let (rest, carry) := incrementDigits rest
    if !carry then (digit :: rest, false)
    else if digit + 1 ≤ 9 then ((digit + 1) :: rest, false) else (0 :: rest, true)

/-- Round decimal digits to {lit}`round` significant digits as {lit}`sqlite3FpDecode`
does for a positive {lit}`round`, then drop trailing zeros: the digits and the position
of the decimal point after the first digit ({lit}`iDP`). A carry out of the first digit
adds a leading 1. -/
def roundDigits (round maximum : Nat) (digits : List Nat) (point : Int) : List Nat × Int :=
  let (digits, point) :=
    if round > 0 && (round < digits.length || digits.length > maximum) then
      let round := min round maximum
      let kept := digits.take round
      if digits.getD round 0 ≥ 5 then
        match incrementDigits kept with
        | (kept, false) => (kept, point)
        | (kept, true) => (1 :: kept, point + 1)
      else (kept, point)
    else (digits, point)
  let trimmed := (digits.reverse.dropWhile (· == 0)).reverse
  (if trimmed.isEmpty then [0] else trimmed, point)

/-- The greatest number of significant digits of {lit}`sqlite3FpDecode`: 26 under the
{lit}`!` flag of SQLite's printf ({lit}`alternate`), else 16. A decoding with more digits
is rounded to it. -/
def printfDigitLimit (alternate : Bool) : Nat := if alternate then 26 else 16

/-- {lit}`sqlite3FpDecode` of a double: its sign, its significant digits and the position
of the decimal point after the first digit ({lit}`iDP`). A positive {lit}`round` keeps
that many significant digits; zero or less keeps {lit}`-round` digits after the decimal
point. {lit}`alternate` is the {lit}`!` flag ({name}`printfDigitLimit`). Zero gives the
digit 0 and the point 1. -/
def decodeDouble (alternate : Bool) (value : Float) (round : Int) : Bool × List Nat × Int :=
  if value == 0 then (false, [0], 1) else
  let negative := value < 0
  let (digits, exponent) := fpDigits (if negative then -value else value)
  let point : Int := digits.length + exponent
  let (digits, point, round) :=
    if round > 0 then (digits, point, round) else
    let round := point - round
    if round == 0 && digits.headD 0 ≥ 5 then (0 :: digits, point + 1, 1) else (digits, point, round)
  let (digits, point) := roundDigits round.toNat (printfDigitLimit alternate) digits point
  (negative, digits, point)

/-- The ASCII byte of a decimal digit. -/
def digitByte (digit : Nat) : UInt8 := (48 + digit).toUInt8

/-- The fixed-point bytes of decoded digits with {lit}`precision` digits after the
point, as the {lit}`etFLOAT` branch writes them: the integer digits (or one zero), the
point when the precision is positive or {lit}`forcePoint` holds ({lit}`flag_dp`), zeros
before the first significant digit, then the digits, with zeros past the last one. -/
def fixedDigitBytes (forcePoint : Bool) (digits : List Nat) (point : Int) (precision : Nat) : List UInt8 :=
  let byteAt := fun (index : Nat) => digitByte (digits.getD index 0)
  let whole := if point ≤ 0 then [48] else (List.range point.toNat).map byteAt
  let used := if point ≤ 0 then 0 else point.toNat
  let zeros := min precision (if point < 0 then (-point).toNat else 0)
  let fraction := List.replicate zeros 48 ++ (List.range (precision - zeros)).map (fun index => byteAt (used + index))
  whole ++ (if precision > 0 || forcePoint then 46 :: fraction else [])

/-- Remove the trailing zeros after a point, as {lit}`%g` does ({lit}`flag_rtz`). A point
that would end the text is removed, or keeps one zero under the {lit}`!` flag
({lit}`alternate`). A text without a point stays. -/
def trimGeneralFraction (alternate : Bool) (bytes : List UInt8) : List UInt8 :=
  if !bytes.contains 46 then bytes else
  let trimmed := (bytes.reverse.dropWhile (· == 48)).reverse
  if trimmed.getLast? == some 46 then (if alternate then trimmed ++ [48] else trimmed.dropLast) else trimmed

/-- The exponent suffix of {lit}`%e` as bytes: {lit}`e`, the sign, and two or three
digits. -/
def exponentSuffixBytes (exponent : Int) : List UInt8 :=
  let magnitude := exponent.natAbs
  let hundreds := if magnitude ≥ 100 then [digitByte (magnitude / 100)] else []
  [101, if exponent < 0 then 45 else 43] ++ hundreds ++ [digitByte (magnitude % 100 / 10), digitByte (magnitude % 10)]

/-- The least decimal exponent that {lit}`%g` writes in plain notation; below it, the
text uses exponent notation. -/
def plainExponentMinimum : Int := -4

/-- A double by {lit}`%.Pg` ({lit}`etGENERIC`), or {lit}`%!.Pg` when {lit}`alternate`
holds: {lit}`precision` significant digits, plain notation for a decimal exponent from
{name}`plainExponentMinimum` to one less than the precision, else exponent notation,
then {name}`trimGeneralFraction`. Under the {lit}`!` flag the text always has a point.
For example {lean}`formatGeneral 16 false 2.5` is the bytes of {lit}`2.5`. -/
def formatGeneral (precision : Nat) (alternate : Bool) (value : Float) : List UInt8 :=
  let (negative, digits, point) := decodeDouble alternate value precision
  let sign : List UInt8 := if negative then [45] else []
  let exponent := point - 1
  let last : Int := precision - 1
  if exponent < plainExponentMinimum || exponent > last then
    sign ++ trimGeneralFraction alternate (fixedDigitBytes alternate digits 1 (precision - 1)) ++
      exponentSuffixBytes exponent
  else sign ++ trimGeneralFraction alternate (fixedDigitBytes alternate digits point (last - exponent).toNat)

/-- The significant digits of a REAL as text: the precision 15 of {lit}`%!.15g`. -/
def realTextDigits : Nat := 15

/-- SQLite's text of a REAL as bytes ({lit}`vdbeMemRenderNum` with {lit}`%!.15g`):
{lit}`0.0` for either zero, {lit}`Inf` and {lit}`-Inf` for the infinities, else
{name}`formatGeneral` with {name}`realTextDigits` digits and the {lit}`!` flag. SQLite
stores no NaN; a NaN gives {lit}`NaN`. -/
def realText (value : Float) : List UInt8 :=
  if value.isNaN then bytes! "NaN"
  else if value == 0 then bytes! "0.0"
  else if value.isInf then (if value < 0 then bytes! "-Inf" else bytes! "Inf")
  else formatGeneral realTextDigits true value

end Belay.Sqlite.Model
