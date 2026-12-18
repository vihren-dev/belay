module

public import Belay.Sqlite.Model.Values.Core.Functions
public import Belay.Sqlite.Model.Values.Core.Names
import Belay.Sqlite.Model.Values.Scalar.Arithmetic

public section

set_option doc.verso true

/-! Text as bytes (ADR 0013, step 8): the ASCII case folding and NUL termination that the
SQLite readers of JSON, dates and identifiers share, and a literal for fixed byte texts.
SQLite's text may be invalid UTF-8, so the model compares bytes. -/

namespace Belay.Sqlite.Model

/-- The bytes before the first NUL: what SQLite reads from a value as a C string
({lit}`sqlite3_value_text`). Without a NUL, every byte. -/
def bytesBeforeNul (bytes : List UInt8) : List UInt8 := bytes.takeWhile (· != 0)

end Belay.Sqlite.Model

/-! SQLite 3.51.0's reading and writing of UTF-8 text in its functions ({lit}`sqlite3Utf8Read`,
{lit}`SQLITE_SKIP_UTF8`, {lit}`sqlite3AppendOneUtf8Character`), over byte lists that the
kernel reduces. The text of a function argument is a C string, so these functions see the
bytes before the first NUL ({lit}`bytesBeforeNul`). -/

namespace Belay.Sqlite.Model.Resolved

/-- The value bits of a lead byte of {lit}`0xC0` or more ({lit}`sqlite3Utf8Trans1`): the bits after
the length prefix of a two-, three- or four-byte form, and zero for the longer forms that
UTF-8 does not have. -/
def utf8LeadBits (byte : UInt8) : UInt32 :=
  let index := byte.toNat - 0xC0
  (if index < 32 then index else if index < 48 then index - 32 else if index < 56 then index - 48
    else if index < 60 then index - 56 else if index < 62 then index - 60 else 0).toUInt32

/-- The continuation bytes ({lit}`0x80` to {lit}`0xBF`) at the start of the bytes folded into a
code point, and the bytes after them. The shift wraps at 32 bits, as in SQLite. -/
def utf8Continue (code : UInt32) : List UInt8 → UInt32 × List UInt8
  | byte :: rest => if byte &&& 0xC0 == 0x80 then utf8Continue ((code <<< 6) + (byte &&& 0x3F).toUInt32) rest
    else (code, byte :: rest)
  | [] => (code, [])

/-- The next character of a C string and the bytes after it ({lit}`sqlite3Utf8Read`): 0 at the
end; an ASCII byte as it is; a lead byte with its continuation bytes, and {lit}`U+FFFD` for an
overlong form, a surrogate, {lit}`U+FFFE` and {lit}`U+FFFF`. For example,
{lean}`(utf8Read [0xC3, 0xA9]).1 = 0xE9`. -/
def utf8Read : List UInt8 → UInt32 × List UInt8
  | [] => (0, [])
  | byte :: rest =>
    if byte < 0xC0 then (byte.toUInt32, rest)
    else
      let (code, after) := utf8Continue (utf8LeadBits byte) rest
      (if code < 0x80 || code &&& 0xFFFFF800 == 0xD800 || code &&& 0xFFFFFFFE == 0xFFFE then 0xFFFD else code, after)

/-- The bytes after the next character of a C string ({lit}`SQLITE_SKIP_UTF8`): one byte, and
the continuation bytes after a lead byte of {lit}`0xC0` or more. -/
def utf8Skip : List UInt8 → List UInt8
  | [] => []
  | byte :: rest => if byte < 0xC0 then rest else rest.dropWhile (· &&& 0xC0 == 0x80)

/-- The UTF-8 bytes of a code point below {lit}`0x200000`, in one to four bytes, as SQLite's
{lit}`char` and {lit}`sqlite3AppendOneUtf8Character` write them. -/
def utf8Bytes (code : UInt32) : List UInt8 :=
  let byte := fun (base : UInt32) (shift : UInt32) (mask : UInt32) => (base + ((code >>> shift) &&& mask)).toUInt8
  if code < 0x80 then [code.toUInt8]
  else if code < 0x800 then [byte 0xC0 6 0x1F, byte 0x80 0 0x3F]
  else if code < 0x10000 then [byte 0xE0 12 0x0F, byte 0x80 6 0x3F, byte 0x80 0 0x3F]
  else [byte 0xF0 18 0x07, byte 0x80 12 0x3F, byte 0x80 6 0x3F, byte 0x80 0 0x3F]

/-! The pattern matching of {lit}`LIKE` and {lit}`GLOB` (ADR 0015, slice 1), a port of SQLite
3.51.0's {lit}`patternCompare` over C strings. SQLite's function recurses at each wildcard; the
port recurses on a fuel bound ({lit}`patternFuel`), so that the kernel
reduces it. -/

/-- The wildcards of a pattern dialect ({lit}`struct compareInfo`): the character that matches
any text, the one that matches one character (0 when an {lit}`ESCAPE` disables it), the start
of a character class (0 for none) and whether ASCII case is ignored. -/
structure PatternDialect where
  /-- {lit}`%` or {lit}`*`, or 0 when the escape character is this character. -/
  matchAll : UInt32
  /-- {lit}`_` or {lit}`?`, or 0 when the escape character is this character. -/
  matchOne : UInt32
  /-- {lit}`[` for {lit}`GLOB`, 0 for {lit}`LIKE`. -/
  matchSet : UInt32
  /-- Whether ASCII letters compare without case ({lit}`LIKE`). -/
  noCase : Bool
  deriving Repr, DecidableEq

/-- {lit}`GLOB`: {lit}`*`, {lit}`?`, {lit}`[...]`, with case. -/
def globDialect : PatternDialect := { matchAll := 42, matchOne := 63, matchSet := 91, noCase := false }

/-- {lit}`LIKE`: {lit}`%` and {lit}`_`, without ASCII case. -/
def likeDialect : PatternDialect := { matchAll := 37, matchOne := 95, matchSet := 0, noCase := true }

/-- The outcome of a comparison ({lit}`SQLITE_MATCH`, {lit}`SQLITE_NOMATCH`,
{lit}`SQLITE_NOWILDCARDMATCH`): the last stops the search at the wildcards before. -/
inductive PatternResult where
  /-- The string matches the pattern. -/
  | matched
  /-- The string does not match; a wildcard before may try another place. -/
  | noMatch
  /-- The string does not match at any place of the wildcards before. -/
  | noWildcardMatch
  deriving Repr, DecidableEq

/-- An ASCII code point in lower case; other code points stay. -/
def lowerCode (code : UInt32) : UInt32 := if 65 ≤ code && code ≤ 90 then code + 32 else code

/-- An ASCII code point in upper case; other code points stay. -/
def upperCode (code : UInt32) : UInt32 := if 97 ≤ code && code ≤ 122 then code - 32 else code

/-- The members of a character class after its first one: whether the class matches the
character (with {lit}`invert` applied), and the pattern after the {lit}`]`; none when the
pattern ends first. {lit}`a-z` is a range of the member before the {lit}`-`. The fuel bounds
the members. -/
def classMembers (character : UInt32) (invert : Bool) :
    Nat → Bool → UInt32 → UInt32 → List UInt8 → Option (Bool × List UInt8)
  | 0, _, _, _, _ => none
  | fuel + 1, seen, prior, member, pattern =>
    if member == 0 then none
    else if member == 93 then some (seen != invert, pattern)
    else
      let next := pattern.headD 0
      if member == 45 && next != 93 && next != 0 && prior > 0 then
        let (high, after) := utf8Read pattern
        let (following, later) := utf8Read after
        classMembers character invert fuel (seen || (prior ≤ character && character ≤ high)) 0 following later
      else
        let (following, later) := utf8Read pattern
        classMembers character invert fuel (seen || character == member) member following later

/-- Whether a character class matches the character, and the pattern after its {lit}`]`; none
for a class that the pattern does not close. {lit}`^` first negates, a {lit}`]` first is a
member, and {lit}`a-z` is a range. The fuel bounds the members. -/
def classMatches (fuel : Nat) (character : UInt32) (pattern : List UInt8) : Option (Bool × List UInt8) :=
  let (first, rest) := utf8Read pattern
  let (invert, first, rest) := if first == 94 then (true, utf8Read rest |>.1, utf8Read rest |>.2) else (false, first, rest)
  let (seen, first, rest) := if first == 93 then (character == 93, utf8Read rest |>.1, utf8Read rest |>.2)
    else (false, first, rest)
  classMembers character invert fuel seen 0 first rest

mutual
/-- {lit}`patternCompare` of a pattern and a C string, with the escape character
({lit}`matchOther`: the {lit}`ESCAPE` character of {lit}`LIKE`, {lit}`[` of {lit}`GLOB`). The fuel
bounds the steps; {lit}`patternFuel` is enough, and an empty fuel gives no match. -/
def patternCompare (dialect : PatternDialect) (escape : UInt32) : Nat → List UInt8 → List UInt8 → PatternResult
  | 0, _, _ => .noMatch
  | fuel + 1, pattern, string =>
    let (character, rest) := utf8Read pattern
    if character == 0 then (if string.isEmpty then .matched else .noMatch)
    else if character == dialect.matchAll then matchAll dialect escape fuel rest string
    else if character == escape && dialect.matchSet != 0 then
      let (found, after) := utf8Read string
      if found == 0 then .noMatch
      else match classMatches fuel found rest with
        | some (true, later) => patternCompare dialect escape fuel later after
        | some (false, _) | none => .noMatch
    else
      let (character, rest, escaped) :=
        if character == escape then (utf8Read rest |>.1, utf8Read rest |>.2, true) else (character, rest, false)
      if character == 0 then .noMatch
      else
        let (found, after) := utf8Read string
        if character == found then patternCompare dialect escape fuel rest after
        else if dialect.noCase && lowerCode character == lowerCode found && character < 128 && found < 128 then
          patternCompare dialect escape fuel rest after
        else if character == dialect.matchOne && !escaped && found != 0 then patternCompare dialect escape fuel rest after
        else .noMatch

/-- The part of {lit}`patternCompare` after a {lit}`%` or {lit}`*`: skip the wildcards that
follow, consuming one character of the string for each {lit}`_` or {lit}`?`, then search the
string for the next character of the pattern and compare the rest at each place. -/
def matchAll (dialect : PatternDialect) (escape : UInt32) : Nat → List UInt8 → List UInt8 → PatternResult
  | 0, _, _ => .noMatch
  | fuel + 1, pattern, string =>
    let (character, rest) := utf8Read pattern
    if character == dialect.matchAll then matchAll dialect escape fuel rest string
    else if character == dialect.matchOne && dialect.matchOne != 0 then
      let (found, after) := utf8Read string
      if found == 0 then .noWildcardMatch else matchAll dialect escape fuel rest after
    else if character == 0 then .matched
    else if character == escape && dialect.matchSet != 0 then classSearch dialect escape fuel pattern string
    else
      let (character, rest) := if character == escape then utf8Read rest else (character, rest)
      if character == 0 then .noWildcardMatch
      else if character < 128 then byteSearch dialect escape fuel character rest string
      else codeSearch dialect escape fuel character rest string

/-- Search for a class after a wildcard: compare the pattern from its {lit}`[` at each place of
the string. -/
def classSearch (dialect : PatternDialect) (escape : UInt32) : Nat → List UInt8 → List UInt8 → PatternResult
  | 0, _, _ => .noMatch
  | fuel + 1, pattern, string =>
    if string.isEmpty then .noWildcardMatch
    else match patternCompare dialect escape fuel pattern string with
      | .noMatch => classSearch dialect escape fuel pattern (utf8Skip string)
      | .matched => .matched
      | .noWildcardMatch => .noWildcardMatch

/-- Search for an ASCII character after a wildcard, as {lit}`strcspn` does over bytes, in both
cases for {lit}`LIKE`, and compare the rest of the pattern after each place. -/
def byteSearch (dialect : PatternDialect) (escape : UInt32) : Nat → UInt32 → List UInt8 → List UInt8 → PatternResult
  | 0, _, _, _ => .noMatch
  | fuel + 1, character, pattern, string =>
    match string.dropWhile fun byte =>
        !(byte.toUInt32 == character || (dialect.noCase && (byte.toUInt32 == upperCode character ||
          byte.toUInt32 == lowerCode character)))
      with
    | [] => .noWildcardMatch
    | _ :: after => match patternCompare dialect escape fuel pattern after with
      | .noMatch => byteSearch dialect escape fuel character pattern after
      | .matched => .matched
      | .noWildcardMatch => .noWildcardMatch

/-- Search for a character of two or more bytes after a wildcard, character by character, and
compare the rest of the pattern after each place. -/
def codeSearch (dialect : PatternDialect) (escape : UInt32) : Nat → UInt32 → List UInt8 → List UInt8 → PatternResult
  | 0, _, _, _ => .noMatch
  | fuel + 1, character, pattern, string =>
    let (found, after) := utf8Read string
    if found == 0 then .noWildcardMatch
    else if found != character then codeSearch dialect escape fuel character pattern after
    else match patternCompare dialect escape fuel pattern after with
      | .noMatch => codeSearch dialect escape fuel character pattern after
      | .matched => .matched
      | .noWildcardMatch => .noWildcardMatch
end

/-- A fuel that is enough for {name}`patternCompare`: each step consumes a byte of the pattern
or of the string, and each wildcard nests at most once per pattern byte. -/
def patternFuel (pattern string : List UInt8) : Nat := (pattern.length + 2) * (pattern.length + string.length + 2)

/-- Whether the C string matches the pattern ({lit}`patternCompare` is {lit}`SQLITE_MATCH`). -/
def patternMatches (dialect : PatternDialect) (escape : UInt32) (pattern string : List UInt8) : Bool :=
  let pattern := bytesBeforeNul pattern
  let string := bytesBeforeNul string
  patternCompare dialect escape (patternFuel pattern string) pattern string == .matched

/-! The text functions of ADR 0015, slice 1, ported from SQLite 3.51.0's {lit}`func.c` over byte
lists: {lit}`lower`, {lit}`upper`, {lit}`substr`, {lit}`instr`, {lit}`replace`, the {lit}`trim`
family, {lit}`concat` and {lit}`concat_ws`; {lit}`Codes.lean` has the functions of bytes and
code points. Each function reads its arguments as SQLite's C functions do: some read all
the bytes of a value ({lit}`sqlite3_value_bytes`), others a C string that ends at the first
NUL. -/

/-- An ASCII letter in lower case ({lit}`sqlite3Tolower`); other bytes stay. -/
def lowerByte (byte : UInt8) : UInt8 := if 65 ≤ byte && byte ≤ 90 then byte + 32 else byte

/-- An ASCII letter in upper case ({lit}`sqlite3Toupper`); other bytes stay. -/
def upperByte (byte : UInt8) : UInt8 := if 97 ≤ byte && byte ≤ 122 then byte - 32 else byte

/-- The text of a value with its bytes mapped, as {lit}`lower` and {lit}`upper` do over all
the bytes of the value as text; NULL stays NULL. -/
def mapText (change : UInt8 → UInt8) : Value → Value
  | .null => .null
  | value@(.integer _) | value@(.real _) | value@(.text _) | value@(.blob _) => .text (value.textBytes.map change)

/-- SQLite's length limit ({lit}`SQLITE_LIMIT_LENGTH`, 1000000000 by default): the count of
{lit}`substr` without a count argument. -/
def lengthLimit : Int := 1000000000

/-- {lit}`substr(x, start [, count])` ({lit}`substrFunc`): characters of text before its first NUL,
or bytes of a BLOB. A positive start counts from 1, a negative one from the end, and a zero
start takes one character less; a negative count takes the characters before the start. A
NULL value, a NULL count, a NULL start of 0, and an empty BLOB, which SQLite reads as no pointer, give
NULL. Without a count, the count is
{name}`lengthLimit`. -/
def substrValue (value start : Value) (count : Option Value) : Value :=
  if value.isNull || value == .blob [] then .null
  else if count.any (·.isNull) then .null
  else if start.isNull then .null
  else
    let blob := value matches .blob _
    let bytes := if blob then value.textBytes else bytesBeforeNul value.textBytes
    let p1 := start.toInt64
    let p2 := (count.map Value.toInt64).getD lengthLimit
    let length : Int := if blob then bytes.length else if p1 < 0 then
      (bytes.filter fun byte => byte &&& 0xC0 != 0x80).length else 0
    let (p1, p2) :=
      if p1 < 0 then
        let p1 := p1 + length
        if p1 < 0 then (0, if p2 < 0 then 0 else p2 + p1) else (p1, p2)
      else if p1 > 0 then (p1 - 1, p2)
      else (p1, if p2 > 0 then p2 - 1 else p2)
    let (p1, p2) := if p2 < 0 then (if p2 < -p1 then (0, p1) else (p1 + p2, -p2)) else (p1, p2)
    if blob then
      let length := bytes.length
      if p1 ≥ length then .blob [] else .blob ((bytes.drop p1.toNat).take p2.toNat)
    else
      let skip := fun (count : Nat) (text : List UInt8) =>
        (List.range (min count text.length)).foldl (fun rest _ => utf8Skip rest) text
      let from_ := skip p1.toNat bytes
      let rest := skip p2.toNat from_
      .text (from_.take (from_.length - rest.length))

/-- The position of the needle in the text from {lit}`position` on, as {lit}`instrFunc` searches:
one step per character of text ({lit}`characters`) or per byte, 0 when the needle is longer
than the rest. The fuel bounds the steps. -/
def instrSearch (needle : List UInt8) (characters : Bool) : List UInt8 → Nat → Nat → Nat
  | text, position, 0 => if needle.isPrefixOf text then position else 0
  | text, position, fuel + 1 =>
    if needle.length > text.length then 0
    else if needle.isPrefixOf text then position
    else
      let rest := text.drop 1
      instrSearch needle characters (if characters then rest.dropWhile (· &&& 0xC0 == 0x80) else rest)
        (position + 1) fuel

/-- The 1-based position of the first occurrence of the needle ({lit}`instrFunc`), counted in
characters for text and in bytes when both are BLOBs, 1 for an empty needle, 0 when it does not
occur, and NULL when an argument is NULL. Text compares all the bytes of the values; a BLOB
and a text compare as text. The fuel is the length of the haystack. -/
def instrValue (haystack needle : Value) : Value :=
  if haystack.isNull || needle.isNull then .null
  else
    let blobs := (haystack matches .blob _) && (needle matches .blob _)
    let needleBytes := needle.textBytes
    let haystackBytes := haystack.textBytes
    .integer (if needleBytes.isEmpty then 1 else instrSearch needleBytes (!blobs) haystackBytes 1 haystackBytes.length)

/-- The bytes with each occurrence of the pattern, from the left and without overlap, replaced.
The fuel bounds the steps; the length of the bytes is enough. -/
def replaceAll (pattern replacement : List UInt8) : Nat → List UInt8 → List UInt8
  | 0, text => text
  | fuel + 1, text =>
    match text with
    | [] => []
    | byte :: rest =>
      if pattern.isPrefixOf text then replacement ++ replaceAll pattern replacement fuel (text.drop pattern.length)
      else byte :: replaceAll pattern replacement fuel rest

/-- {lit}`replace(x, pattern, replacement)` ({lit}`replaceFunc`): each occurrence of the pattern
in the bytes of {lit}`x`, from the left and without overlap, replaced. A NULL argument gives
NULL; a pattern that is empty or starts with NUL gives {lit}`x` as text. -/
def replaceValue (value pattern replacement : Value) : Value :=
  if value.isNull || pattern.isNull then .null
  else
    let patternBytes := pattern.textBytes
    if patternBytes.headD 0 == 0 then .text value.textBytes
    else if replacement.isNull then .null
    else
      let bytes := value.textBytes
      .text (replaceAll patternBytes replacement.textBytes bytes.length bytes)

/-- The UTF-8 characters of a C string, each as its bytes ({lit}`SQLITE_SKIP_UTF8`). -/
def utf8Characters (fuel : Nat) (bytes : List UInt8) : List (List UInt8) :=
  match fuel, bytes with
  | 0, _ | _, [] => []
  | fuel + 1, text =>
    let rest := utf8Skip text
    text.take (text.length - rest.length) :: utf8Characters fuel rest

/-- The bytes without the characters of the set at the start, as {lit}`trimFunc` cuts them: the
first character of the set that starts the bytes, again until none does. The fuel bounds the
cuts. -/
def trimFront (set : List (List UInt8)) : Nat → List UInt8 → List UInt8
  | 0, text => text
  | fuel + 1, text => match set.find? fun character => !character.isEmpty && character.isPrefixOf text with
    | some character => trimFront set fuel (text.drop character.length)
    | none => text

/-- The bytes without the characters of the set at the end, as {name}`trimFront` cuts the start. -/
def trimBack (set : List (List UInt8)) : Nat → List UInt8 → List UInt8
  | 0, text => text
  | fuel + 1, text =>
    match set.find? fun character => !character.isEmpty && character.reverse.isPrefixOf text.reverse with
    | some character => trimBack set fuel (text.take (text.length - character.length))
    | none => text

/-- {lit}`trim(x [, characters])` and its sides ({lit}`trimFunc`): the bytes of {lit}`x` without
the characters of the set at the cut ends; the set is a space without a second argument, and
the characters of its C string with one. NULL gives NULL; an empty set cuts nothing. -/
def trimValue (side : TrimSide) (value : Value) (characters : Option Value) : Value :=
  if value.isNull || characters.any (·.isNull) then .null
  else
    let set := match characters with
      | none => [[32]]
      | some set => let bytes := bytesBeforeNul set.textBytes; utf8Characters bytes.length bytes
    let bytes := value.textBytes
    if set.isEmpty then .text bytes
    else
      let bytes := if side == .trailing then bytes else trimFront set bytes.length bytes
      .text (if side == .leading then bytes else trimBack set bytes.length bytes)

/-- {lit}`concat(x, ...)` and {lit}`concat_ws(separator, x, ...)` ({lit}`concatFuncCore`): the text of
all the bytes of the arguments that are not NULL, with the separator between two of them. -/
def concatValue (separator : List UInt8) (values : List Value) : Value :=
  .text (List.intercalate separator ((values.filter (!·.isNull)).map Value.textBytes))

/-! The functions of ADR 0015, slice 1, that read or write bytes and code points, ported from
SQLite 3.51.0's {lit}`func.c`: {lit}`hex`, {lit}`unhex`, {lit}`char`, {lit}`unicode` and
{lit}`unistr`. -/

/-- An upper-case hexadecimal digit of a nibble. -/
def hexDigit (nibble : UInt8) : UInt8 := if nibble < 10 then 48 + nibble else 55 + nibble

/-- {lit}`hex(x)` ({lit}`hexFunc`): two upper-case hexadecimal digits for each byte of the value
as a BLOB or text; NULL gives empty text. -/
def hexValue (value : Value) : Value :=
  .text (value.textBytes.flatMap fun (byte : UInt8) => [hexDigit (byte >>> 4), hexDigit (byte &&& 15)])

/-- The value of a hexadecimal digit, or none. -/
def hexDigitValue (byte : UInt8) : Option UInt8 :=
  if 48 ≤ byte && byte ≤ 57 then some (byte - 48)
  else if 65 ≤ byte && byte ≤ 70 then some (byte - 55)
  else if 97 ≤ byte && byte ≤ 102 then some (byte - 87)
  else none

/-- The bytes of the hexadecimal digit pairs of a C string, skipping the code points of
{lit}`skip` between pairs ({lit}`unhexFunc`); none for an odd digit or another character. The
fuel bounds the steps. -/
def unhexBytes (skip : List UInt32) : Nat → List UInt8 → Option (List UInt8)
  | 0, _ => some []
  | _, [] => some []
  | fuel + 1, text@(high :: rest) => match hexDigitValue high with
    | some upper => match rest with
      | low :: after => match hexDigitValue low with
        | some lower => (((upper <<< 4) ||| lower) :: ·) <$> unhexBytes skip fuel after
        | none => none
      | [] => none
    | none =>
      let (character, after) := utf8Read text
      if skip.contains character then unhexBytes skip fuel after else none

/-- {lit}`unhex(x [, ignored])` ({lit}`unhexFunc`): the BLOB of the hexadecimal digit pairs of the C
string {lit}`x`; a character of {lit}`ignored` between pairs is skipped. A NULL argument, an odd
digit, or another character gives NULL. -/
def unhexValue (value : Value) (ignored : Option Value) : Value :=
  if value.isNull || ignored.any (·.isNull) then .null
  else
    let skip := ((ignored.map fun pass => utf8Characters pass.textBytes.length pass.textBytes).getD []).map
      fun character => (utf8Read character).1
    let bytes := bytesBeforeNul value.textBytes
    match unhexBytes skip bytes.length bytes with
    | some blob => .blob blob
    | none => .null

/-- {lit}`char(x, ...)` ({lit}`charFunc`): the text of the code points of the integer values, with
{lit}`U+FFFD` for a value below 0 or above {lit}`0x10FFFF`. -/
def charValue (values : List Value) : Value :=
  .text (values.flatMap fun value =>
    let code := value.toInt64
    utf8Bytes (if code < 0 || code > 0x10FFFF then 0xFFFD else code.toNat.toUInt32))

/-- {lit}`unicode(x)` ({lit}`unicodeFunc`): the code point of the first character of the C string,
NULL for NULL and for empty text. -/
def unicodeValue (value : Value) : Value :=
  if value.isNull then .null
  else match bytesBeforeNul value.textBytes with
    | [] => .null
    | bytes => .integer (utf8Read bytes).1.toNat

/-- Whether the next {lit}`count` bytes are hexadecimal digits, with their value. -/
def hexCode (count : Nat) (bytes : List UInt8) : Option UInt32 :=
  let digits := bytes.take count
  if digits.length != count then none
  else digits.foldlM (fun code byte => (hexDigitValue byte).map fun digit => code * 16 + digit.toUInt32) 0

/-- The bytes with their Unicode escapes replaced ({lit}`unistrFunc`): {lit}`\\\\`, {lit}`\\XXXX`,
{lit}`\\uXXXX`, {lit}`\\+XXXXXX` and {lit}`\\UXXXXXXXX`, before the first NUL; none for another
backslash. The fuel bounds the steps. -/
def unistrBytes : Nat → List UInt8 → Option (List UInt8)
  | 0, text => some text
  | _, [] => some []
  | fuel + 1, byte :: rest =>
    if byte == 0 then some (byte :: rest)
    else if byte != 92 then (byte :: ·) <$> unistrBytes fuel rest
    else match rest with
      | 92 :: after => (92 :: ·) <$> unistrBytes fuel after
      | 43 :: after => (hexCode 6 after).bind fun code => (utf8Bytes code ++ ·) <$> unistrBytes fuel (after.drop 6)
      | 117 :: after => (hexCode 4 after).bind fun code => (utf8Bytes code ++ ·) <$> unistrBytes fuel (after.drop 4)
      | 85 :: after => (hexCode 8 after).bind fun code => (utf8Bytes code ++ ·) <$> unistrBytes fuel (after.drop 8)
      | after => (hexCode 4 after).bind fun code => (utf8Bytes code ++ ·) <$> unistrBytes fuel (after.drop 4)

/-- {lit}`unistr(x)` ({lit}`unistrFunc`): the text with its escapes replaced: {lit}`\\` by a backslash,
and {lit}`\XXXX`, {lit}`\uXXXX`, {lit}`\+XXXXXX` and {lit}`\UXXXXXXXX` by the UTF-8 bytes of the code
point. Escapes count only before the first NUL; the bytes after it stay. NULL gives NULL, and
any other backslash fails with {lit}`invalid Unicode escape` (none). -/
def unistrValue (value : Value) : Option Value :=
  if value.isNull then some .null
  else
    let bytes := value.textBytes
    (Value.text ·) <$> unistrBytes bytes.length bytes

end Belay.Sqlite.Model.Resolved
