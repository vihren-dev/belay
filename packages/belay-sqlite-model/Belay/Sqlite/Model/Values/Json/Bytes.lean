module

import Belay.Sqlite.Model.Values.Core.Names

public section

set_option doc.verso true

/-! Byte classes of the SQLite 3.51.0 JSON reader ({lit}`jsonIsSpace`, {lit}`jsonIsOk`,
{lit}`sqlite3CtypeMap`) and its JSON5 white space ({lit}`json5Whitespace`). SQLite reads
the JSON text as a NUL-terminated C string, so the model reads byte 0 past the end. -/

namespace Belay.Sqlite.Model.Json

/-- The byte at an index of a text, or 0 past the end. SQLite reads a NUL-terminated
buffer, so a read past the last byte gives the terminator. -/
def byteAt (text : Array UInt8) (index : Nat) : UInt8 := text.getD index 0

/-- Whether a byte is JSON white space for SQLite ({lit}`jsonIsspace`): tab, line feed,
carriage return or space. Vertical tab and form feed are JSON5 white space only. -/
def isJsonSpace (byte : UInt8) : Bool := byte == 9 || byte == 10 || byte == 13 || byte == 32

/-- Whether a string byte needs no special handling ({lit}`jsonIsOk`): every byte except
control bytes, the double quote, the single quote and the backslash. -/
def isJsonOk (byte : UInt8) : Bool := byte ≥ 0x20 && byte != 0x22 && byte != 0x27 && byte != 0x5c

/-- Whether a byte is an ASCII digit ({lit}`sqlite3Isdigit`). -/
def isAsciiDigit (byte : UInt8) : Bool := 48 ≤ byte && byte ≤ 57

/-- Whether a byte is an ASCII letter ({lit}`sqlite3Isalpha`). -/
def isAsciiAlpha (byte : UInt8) : Bool := (65 ≤ byte && byte ≤ 90) || (97 ≤ byte && byte ≤ 122)

/-- Whether a byte is an ASCII letter or digit ({lit}`sqlite3Isalnum`). -/
def isAsciiAlnum (byte : UInt8) : Bool := isAsciiDigit byte || isAsciiAlpha byte

/-- Whether a byte is an ASCII hexadecimal digit ({lit}`sqlite3Isxdigit`). -/
def isHexDigit (byte : UInt8) : Bool :=
  isAsciiDigit byte || (65 ≤ byte && byte ≤ 70) || (97 ≤ byte && byte ≤ 102)

/-- Whether a byte can start an unquoted JSON5 object label ({lit}`sqlite3JsonId1`): a
letter, {lit}`$`, {lit}`_` or a byte of a non-ASCII character. -/
def isLabelStart (byte : UInt8) : Bool := isAsciiAlpha byte || byte == 36 || byte == 95 || byte ≥ 0x80

/-- Whether a byte can continue an unquoted JSON5 object label ({lit}`sqlite3JsonId2`):
a label start byte or a digit. -/
def isLabelPart (byte : UInt8) : Bool := isLabelStart byte || isAsciiDigit byte

/-- The value of a hexadecimal digit ({lit}`jsonHexToInt`). The arithmetic is SQLite's:
it gives a value in 0 to 15 for every byte, also for a byte that is not a digit. -/
def hexValue (byte : UInt8) : UInt32 :=
  let h := byte.toUInt32
  (h + (9 : UInt32) * ((h >>> 6) &&& 1)) &&& 0xf

/-- Whether the text has a hexadecimal digit at each of {lit}`count` positions from
{lit}`start` ({lit}`jsonIs2Hex`, {lit}`jsonIs4Hex`). -/
def hasHexDigits (text : Array UInt8) (start count : Nat) : Bool :=
  (List.range count).all fun offset => isHexDigit (byteAt text (start + offset))

/-- Whether the first {lit}`count` bytes of a list are hexadecimal digits, with byte 0 after
the end as in {name}`byteAt`: the check of {name}`hasHexDigits` for a reader that walks the
bytes after its position. -/
def hexDigitsAhead (bytes : List UInt8) (count : Nat) : Bool :=
  (List.range count).all fun offset => isHexDigit (bytes.getD offset 0)

/-- The bytes of the text from {lit}`start` up to, not including, {lit}`stop`, with byte 0
for each position past the end, as in {name}`byteAt`. The bytes come from one walk over
the list: a kernel proof that reads each byte by its index ({name}`byteAt`) does work in
proportion to the index, so a slice by indices is quadratic in its length. -/
def slice (text : Array UInt8) (start stop : Nat) : List UInt8 :=
  ((text.toList.drop start) ++ List.replicate (stop - start) 0).take (stop - start)

/-- The first position at or after {lit}`position` that is not a hexadecimal digit. -/
def hexDigitsEnd (text : Array UInt8) : Nat → Nat → Nat
  | 0, position => position
  | fuel + 1, position =>
    if isHexDigit (byteAt text position) then hexDigitsEnd text fuel (position + 1) else position

/-- Whether the text at {lit}`start` begins with the ASCII pattern, with the case of
letters ignored ({lit}`sqlite3StrNICmp`). A NUL byte in the text never matches. -/
def matchesIgnoringCase (text : Array UInt8) (start : Nat) (pattern : List UInt8) : Bool :=
  (List.range pattern.length).all fun offset =>
    lowerAscii (byteAt text (start + offset)) == lowerAscii (pattern.getD offset 0)

/-- Whether the text at {lit}`start` begins with exactly the pattern bytes
({lit}`strncmp`). -/
def matchesExactly (text : Array UInt8) (start : Nat) (pattern : List UInt8) : Bool :=
  (List.range pattern.length).all fun offset => byteAt text (start + offset) == pattern.getD offset 0

/-- The position after the {lit}`*/` that closes a block comment, searched from
{lit}`position`; {lit}`none` when the text ends first. A {lit}`/` closes the comment when
the byte before it is a {lit}`*`. -/
def blockCommentEnd (text : Array UInt8) : Nat → Nat → Option Nat
  | 0, _ => none
  | fuel + 1, position =>
    let byte := byteAt text position
    if byte == 47 && byteAt text (position - 1) == 42 then some (position + 1)
    else if byte == 0 then none
    else blockCommentEnd text fuel (position + 1)

/-- The position after a line comment, searched from {lit}`position`: after the line
feed, the carriage return or the U+2028 or U+2029 separator that ends it, or at the end
of the text. -/
def lineCommentEnd (text : Array UInt8) : Nat → Nat → Nat
  | 0, position => position
  | fuel + 1, position =>
    let byte := byteAt text position
    if byte == 0 then position
    else if byte == 10 || byte == 13 then position + 1
    else if byte == 0xe2 && byteAt text (position + 1) == 0x80
        && (byteAt text (position + 2) == 0xa8 || byteAt text (position + 2) == 0xa9) then position + 3
    else lineCommentEnd text fuel (position + 1)

/-- The length of the multi-byte JSON5 space character at a position, or 0: U+00A0,
U+1680, U+2000 to U+200A, U+2028, U+2029, U+202F, U+205F, U+3000 and U+FEFF. -/
def unicodeSpaceLength (text : Array UInt8) (position : Nat) : Nat :=
  let b0 := byteAt text position
  let b1 := byteAt text (position + 1)
  let b2 := byteAt text (position + 2)
  if b0 == 0xc2 then (if b1 == 0xa0 then 2 else 0)
  else if b0 == 0xe1 then (if b1 == 0x9a && b2 == 0x80 then 3 else 0)
  else if b0 == 0xe2 then
    if b1 == 0x80 then (if b2 ≥ 0x80 && (b2 ≤ 0x8a || b2 == 0xa8 || b2 == 0xa9 || b2 == 0xaf) then 3 else 0)
    else if b1 == 0x81 && b2 == 0x9f then 3 else 0
  else if b0 == 0xe3 then (if b1 == 0x80 && b2 == 0x80 then 3 else 0)
  else if b0 == 0xef then (if b1 == 0xbb && b2 == 0xbf then 3 else 0)
  else 0

/-- Skip JSON5 white space from a position ({lit}`json5Whitespace`): ASCII spaces,
vertical tab, form feed, the Unicode spaces of {name}`unicodeSpaceLength`, block comments
that close and line comments. The result is the first position that is not white
space; an unclosed block comment stops the skip at its {lit}`/`. -/
def json5SpaceEndFrom (text : Array UInt8) : Nat → Nat → Nat
  | 0, position => position
  | fuel + 1, position =>
    let byte := byteAt text position
    if byte == 32 || (9 ≤ byte && byte ≤ 13) then json5SpaceEndFrom text fuel (position + 1)
    else if byte == 47 then
      let next := byteAt text (position + 1)
      if next == 42 && byteAt text (position + 2) != 0 then
        match blockCommentEnd text (text.size + 1) (position + 3) with
        | some after => json5SpaceEndFrom text fuel after
        | none => position
      else if next == 47 then json5SpaceEndFrom text fuel (lineCommentEnd text (text.size + 1) (position + 2))
      else position
    else
      let length := unicodeSpaceLength text position
      if length > 0 then json5SpaceEndFrom text fuel (position + length) else position

/-- The first position at or after {lit}`position` that is not JSON5 white space. -/
def json5SpaceEnd (text : Array UInt8) (position : Nat) : Nat :=
  json5SpaceEndFrom text (text.size + 1) position

/-! SQLite's decoding of JSON string escapes ({lit}`jsonUnescapeOneChar`,
{lit}`jsonBytesToBypass` and {lit}`sqlite3Utf8ReadLimited` in 3.51.0), its conversion of
an escaped string to SQL text (the {lit}`JSONB_TEXTJ` and {lit}`JSONB_TEXT5` case of
{lit}`jsonReturnFromBlob`) and its comparison of object labels
({lit}`jsonLabelCompare`). -/

/-- The code point that {lit}`jsonUnescapeOneChar` gives for a bad escape
({lit}`JSON_INVALID_CHAR`). -/
def invalidChar : UInt32 := 0x99999

/-- The payload bits of a UTF-8 lead byte from {lit}`0xc0` up ({lit}`sqlite3Utf8Trans1`). -/
def utf8LeadBits (byte : UInt8) : UInt32 :=
  let index := byte.toNat - 0xc0
  UInt32.ofNat (if index < 32 then index else if index < 48 then index - 32
    else if index < 56 then index - 48 else if index < 60 then index - 56
    else if index < 62 then index - 60 else 0)

/-- Add continuation bytes to a code point while they are {lit}`10xxxxxx` bytes, at most
{lit}`limit` of them: the code point and the number of bytes read. -/
def utf8Continue : Nat → List UInt8 → UInt32 → UInt32 × Nat
  | 0, _, code => (code, 0)
  | limit + 1, byte :: rest, code =>
    if byte &&& 0xc0 == 0x80 then
      let (code, count) := utf8Continue limit rest ((code <<< 6) + (byte &&& 0x3f).toUInt32)
      (code, count + 1)
    else (code, 0)
  | _ + 1, [], code => (code, 0)

/-- Read one UTF-8 character of at most four bytes ({lit}`sqlite3Utf8ReadLimited`): the
code point and the number of bytes, at least one. Bad UTF-8 gives some code point; SQLite
does not check it. -/
def utf8ReadLimited : List UInt8 → UInt32 × Nat
  | [] => (0, 1)
  | byte :: rest =>
    if byte ≥ 0xc0 then
      let (code, count) := utf8Continue 3 rest (utf8LeadBits byte)
      (code, count + 1)
    else (byte.toUInt32, 1)

/-- The value of the four hexadecimal digits at an index of a list. -/
def hex4At (bytes : List UInt8) (index : Nat) : UInt32 :=
  (hexValue (bytes.getD index 0) <<< 12) + (hexValue (bytes.getD (index + 1) 0) <<< 8)
    + (hexValue (bytes.getD (index + 2) 0) <<< 4) + hexValue (bytes.getD (index + 3) 0)

/-- The length of the line continuations at the start of an escape
({lit}`jsonBytesToBypass`): a backslash before a line feed, a carriage return, a carriage
return and a line feed, or U+2028 or U+2029. -/
def bypassLength : List UInt8 → Nat
  | 92 :: 13 :: 10 :: rest => 3 + bypassLength rest
  | 92 :: 13 :: rest => 2 + bypassLength rest
  | 92 :: 10 :: rest => 2 + bypassLength rest
  | 92 :: 0xe2 :: 0x80 :: last :: rest => if last == 0xa8 || last == 0xa9 then 4 + bypassLength rest else 0
  | _ => 0

/-- Decode the escape at the start of {lit}`bytes`, which starts with a backslash and
ends where the string ends ({lit}`jsonUnescapeOneChar`): the code point and the number of
bytes used. A surrogate pair is one code point. After a line continuation, the next
character is the result; at the end of the string it is 0. -/
def unescapeOneChar : Nat → List UInt8 → UInt32 × Nat
  | 0, bytes => (invalidChar, bytes.length)
  | fuel + 1, bytes =>
    let n := bytes.length
    let byteOf := fun index => bytes.getD index 0
    let escape := byteOf 1
    if n < 2 then (invalidChar, n)
    else if escape == 117 then
      if n < 6 then (invalidChar, n)
      else
        let high := hex4At bytes 2
        let low := hex4At bytes 8
        if high &&& 0xfc00 == 0xd800 && n ≥ 12 && byteOf 6 == 92 && byteOf 7 == 117 && low &&& 0xfc00 == 0xdc00 then
          (((high &&& 0x3ff) <<< 10) + (low &&& 0x3ff) + 0x10000, 12)
        else (high, 6)
    else if escape == 98 then (8, 2) else if escape == 102 then (12, 2)
    else if escape == 110 then (10, 2) else if escape == 114 then (13, 2)
    else if escape == 116 then (9, 2) else if escape == 118 then (11, 2)
    else if escape == 48 then (if n > 2 && isAsciiDigit (byteOf 2) then invalidChar else 0, 2)
    else if escape == 39 || escape == 34 || escape == 47 || escape == 92 then (escape.toUInt32, 2)
    else if escape == 120 then
      if n < 4 then (invalidChar, n) else ((hexValue (byteOf 2) <<< 4) ||| hexValue (byteOf 3), 4)
    else if escape == 0xe2 || escape == 13 || escape == 10 then
      let skip := bypassLength bytes
      if skip == 0 then (invalidChar, n)
      else if skip == n then (0, n)
      else if byteOf skip == 92 then
        let (code, used) := unescapeOneChar fuel (bytes.drop skip)
        (code, skip + used)
      else
        let (code, used) := utf8ReadLimited (bytes.drop skip)
        (code, skip + used)
    else (invalidChar, 2)

/-- The UTF-8 bytes that {lit}`jsonReturnFromBlob` writes for a decoded code point: one
to four bytes, and none for {name}`invalidChar`. A lone surrogate gets three bytes. -/
def encodeCodePoint (code : UInt32) : List UInt8 :=
  let byte : UInt32 → UInt8 := UInt32.toUInt8
  let tail : UInt32 → UInt8 := fun shift => byte ((0x80 : UInt32) ||| ((code >>> shift) &&& 0x3f))
  if code ≤ 0x7f then [byte code]
  else if code ≤ 0x7ff then [byte ((0xc0 : UInt32) ||| (code >>> 6)), tail 0]
  else if code < 0x10000 then [byte ((0xe0 : UInt32) ||| (code >>> 12)), tail 6, tail 0]
  else if code == invalidChar then []
  else [byte ((0xf0 : UInt32) ||| (code >>> 18)), tail 12, tail 6, tail 0]

/-- Decode the escapes of a string payload into SQL text; other bytes stay. -/
def decodeEscapes : Nat → List UInt8 → List UInt8
  | 0, _ => []
  | _ + 1, [] => []
  | fuel + 1, 92 :: rest =>
    let (code, used) := unescapeOneChar (rest.length + 1) (92 :: rest)
    encodeCodePoint code ++ decodeEscapes fuel ((92 :: rest).drop used)
  | fuel + 1, byte :: rest => byte :: decodeEscapes fuel rest

/-- The SQL text of an escaped string payload ({lit}`JSONB_TEXTJ`, {lit}`JSONB_TEXT5`). -/
def unescapeString (payload : List UInt8) : List UInt8 := decodeEscapes (payload.length + 1) payload

/-- The next character of a label for comparison: 0 at the end, a decoded escape when
the label has escapes, else a UTF-8 character; also the rest of the label. -/
def labelChar (bytes : List UInt8) (raw : Bool) : UInt32 × List UInt8 :=
  match bytes with
  | [] => (0, [])
  | byte :: rest =>
    if raw || byte != 92 then
      if byte ≥ 0xc0 then let (code, used) := utf8ReadLimited bytes; (code, bytes.drop used)
      else (byte.toUInt32, rest)
    else let (code, used) := unescapeOneChar bytes.length bytes; (code, bytes.drop used)

/-- Compare two labels character by character ({lit}`jsonLabelCompareEscaped`). The
comparison ends at the first code point 0, so a decoded {lit}`\u0000` ends a label. -/
def labelsMatchEscaped : Nat → List UInt8 → Bool → List UInt8 → Bool → Bool
  | 0, _, _, _, _ => Bool.true
  | fuel + 1, left, rawLeft, right, rawRight =>
    let (leftChar, left) := labelChar left rawLeft
    let (rightChar, right) := labelChar right rawRight
    if leftChar != rightChar then Bool.false
    else if leftChar == 0 then Bool.true
    else labelsMatchEscaped fuel left rawLeft right rawRight

/-- Whether two object labels are equal ({lit}`jsonLabelCompare`): byte equality when
neither has escapes, else the comparison of decoded characters. -/
def labelsMatch (left : List UInt8) (rawLeft : Bool) (right : List UInt8) (rawRight : Bool) : Bool :=
  if rawLeft && rawRight then left == right
  else labelsMatchEscaped (left.length + right.length + 1) left rawLeft right rawRight

end Belay.Sqlite.Model.Json
