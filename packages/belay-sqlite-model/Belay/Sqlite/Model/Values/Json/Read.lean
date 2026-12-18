module

public import Belay.Sqlite.Model.Values.Json.Bytes
public import Belay.Sqlite.Model.Values.Json.Representation

public section

set_option doc.verso true

/-! The scalar part of SQLite's JSON reader ({lit}`jsonTranslateTextToBlob` in 3.51.0):
strings, numbers, the literals and the JSON5 names of infinity and NaN. Each reader
starts at a position of the text and gives the node and the position after it. -/

namespace Belay.Sqlite.Model.Json

/-- The escape class of a string so far. SQLite gives a string the type of its
strongest escape: none, canonical JSON escapes, or JSON5 escapes. -/
inductive StringKind where
  /-- No escapes: {lit}`JSONB_TEXT`. -/
  | plain
  /-- Canonical JSON escapes only: {lit}`JSONB_TEXTJ`. -/
  | json
  /-- A JSON5 escape, a raw control byte or a raw double quote: {lit}`JSONB_TEXT5`. -/
  | json5

/-- The string node of an escape class and a payload. -/
def StringKind.node : StringKind → List UInt8 → JsonNode
  | .plain, payload => .text payload
  | .json, payload => .textj payload
  | .json5, payload => .text5 payload

/-- The class after a canonical JSON escape: a plain string becomes {lit}`json`, and a
JSON5 string stays JSON5. -/
def StringKind.withJsonEscape : StringKind → StringKind
  | .plain => .json
  | .json => .json
  | .json5 => .json5

/-- A scalar value that the reader read: its node, the position after it, and whether
SQLite met no JSON5 form in it, so that {lit}`pParse->hasNonstd` stays clear. -/
structure ScalarRead where
  /-- The node of the value. -/
  node : JsonNode
  /-- The position after the value. -/
  next : Nat
  /-- Whether the value is canonical JSON (RFC 8259) for SQLite. -/
  standard : Bool

/-- Scan a string body from {lit}`position` to the closing {lit}`delimiter`: the position
of the delimiter and the escape class, or {lit}`none` for a syntax error. {lit}`rest` is the
text from {lit}`position` on, with byte 0 past its end as in {name}`byteAt`; walking it keeps a
kernel proof linear in the length of the string. The escapes are those of the reader:
canonical {lit}`\"`, {lit}`\\`, {lit}`\/`, {lit}`\b`, {lit}`\f`, {lit}`\n`, {lit}`\r`, {lit}`\t` and
{lit}`\uXXXX`; JSON5 {lit}`\'`, {lit}`\v`, {lit}`\0` not before a digit, {lit}`\xXX` and line
continuations. A NUL byte is an error. -/
def scanString (delimiter : UInt8) : Nat → Nat → List UInt8 → StringKind → Option (Nat × StringKind)
  | 0, _, _, _ => none
  | fuel + 1, position, rest, kind =>
    let byte := rest.headD 0
    if isJsonOk byte then scanString delimiter fuel (position + 1) rest.tail kind
    else if byte == delimiter then some (position, kind)
    else if byte == 92 then
      let escape := rest.getD 1 0
      let after := rest.getD 2 0
      if escape == 34 || escape == 92 || escape == 47 || escape == 98 || escape == 102
          || escape == 110 || escape == 114 || escape == 116
          || (escape == 117 && hexDigitsAhead (rest.drop 2) 4) then
        scanString delimiter fuel (position + 2) (rest.drop 2) kind.withJsonEscape
      else if escape == 39 || escape == 118 || escape == 10 || (escape == 48 && !isAsciiDigit after)
          || (escape == 0xe2 && after == 0x80
              && (rest.getD 3 0 == 0xa8 || rest.getD 3 0 == 0xa9))
          || (escape == 120 && hexDigitsAhead (rest.drop 2) 2) then
        scanString delimiter fuel (position + 2) (rest.drop 2) .json5
      else if escape == 13 then
        let skip := if after == 10 then 3 else 2
        scanString delimiter fuel (position + skip) (rest.drop skip) .json5
      else none
    else if byte == 0 then none
    else if byte ≤ 0x1f || byte == 34 then scanString delimiter fuel (position + 1) rest.tail .json5
    else scanString delimiter fuel (position + 1) rest.tail kind

/-- Read a string that starts with its delimiter at {lit}`position`: the node and the
position after the closing delimiter. A single-quoted string and a JSON5 string
({lit}`JSONB_TEXT5`) are JSON5. -/
def readString (text : Array UInt8) (position : Nat) : Option ScalarRead :=
  match scanString (byteAt text position) (text.size + 1) (position + 1) (text.toList.drop (position + 1)) .plain with
  | some (close, kind) =>
    some ⟨kind.node (slice text (position + 1) close), close + 1,
      byteAt text position == 34 && !(kind matches .json5)⟩
  | none => none

/-- Whether the byte before an exponent or the end of a number is a point after a
digit, which JSON5 allows. {lit}`start` is the first byte of the number. -/
def pointAfterDigit (text : Array UInt8) (start position : Nat) : Bool :=
  byteAt text (position - 1) == 46 && position ≥ start + 2 && isAsciiDigit (byteAt text (position - 2))

/-- Scan the digits, the point and the exponent of a decimal number from
{lit}`position` ({lit}`parse_number_2`). {lit}`flags` has bit 1 for JSON5 and bit 2 for a
fraction or an exponent. The result is the end position and the flags, or {lit}`none`
for a syntax error. -/
def scanDecimal (text : Array UInt8) (start : Nat) : Nat → Nat → Nat → Bool → Option (Nat × Nat)
  | 0, _, _, _ => none
  | fuel + 1, position, flags, seenExponent =>
    let byte := byteAt text position
    let finishFlags : Option Nat :=
      if byteAt text (position - 1) < 48 then
        (if pointAfterDigit text start position then some (flags ||| 1) else none)
      else some flags
    if isAsciiDigit byte then scanDecimal text start fuel (position + 1) flags seenExponent
    else if byte == 46 then
      if flags &&& 2 != 0 then none else scanDecimal text start fuel (position + 1) (flags ||| 2) seenExponent
    else if byte == 101 || byte == 69 then
      match finishFlags with
      | none => none
      | some flags =>
        if seenExponent then none
        else
          let sign := byteAt text (position + 1)
          let position := if sign == 43 || sign == 45 then position + 1 else position
          if isAsciiDigit (byteAt text (position + 1)) then
            scanDecimal text start fuel (position + 1) (flags ||| 2) Bool.true
          else none
    else finishFlags.map fun flags => (position, flags)

/-- The node of a number from its start, its end and its flags (bit 1 JSON5, bit 2
float); a leading plus sign is not part of the payload. -/
def numberNode (text : Array UInt8) (start stop flags : Nat) : JsonNode :=
  let first := if byteAt text start == 43 then start + 1 else start
  let payload := slice text first stop
  if flags == 0 then .int payload else if flags == 1 then .int5 payload
  else if flags == 2 then .float payload else .float5 payload

/-- Read a decimal number whose digits start after {lit}`start`. A leading plus sign and
the JSON5 flag bit make it JSON5. -/
def readDecimal (text : Array UInt8) (start flags : Nat) : Option ScalarRead :=
  (scanDecimal text start (text.size + 1) (start + 1) flags Bool.false).map fun (stop, flags) =>
    ⟨numberNode text start stop flags, stop, flags &&& 1 == 0 && byteAt text start != 43⟩

/-- Read a hexadecimal JSON5 integer whose digits start at {lit}`digits`. -/
def readHex (text : Array UInt8) (start digits : Nat) : Option ScalarRead :=
  let stop := hexDigitsEnd text (text.size + 1) digits
  some ⟨numberNode text start stop 1, stop, Bool.false⟩

/-- Read a number that starts with a sign at {lit}`start`: a JSON5 infinity, a fraction
without leading digits, a hexadecimal integer or a decimal number. -/
def readSignedNumber (text : Array UInt8) (start : Nat) : Option ScalarRead :=
  let next := byteAt text (start + 1)
  if !isAsciiDigit next then
    if (next == 73 || next == 105) && matchesIgnoringCase text (start + 1) "inf".toUTF8.toList then
      let payload := if byteAt text start == 45 then "-9e999" else "9e999"
      let length := if matchesIgnoringCase text (start + 4) "inity".toUTF8.toList then 9 else 4
      some ⟨.float payload.toUTF8.toList, start + length, Bool.false⟩
    else if next == 46 then readDecimal text start 1
    else none
  else if next == 48 then
    let after := byteAt text (start + 2)
    if isAsciiDigit after then none
    else if (after == 120 || after == 88) && isHexDigit (byteAt text (start + 3)) then readHex text start (start + 4)
    else readDecimal text start 0
  else readDecimal text start 0

/-- Read a number at {lit}`start` (the {lit}`parse_number` case of the reader). A leading
zero is not followed by a digit; {lit}`0x` starts a hexadecimal integer. -/
def readNumber (text : Array UInt8) (start : Nat) : Option ScalarRead :=
  let byte := byteAt text start
  if byte == 46 then
    if isAsciiDigit (byteAt text (start + 1)) then readDecimal text start 3 else none
  else if byte == 43 || byte == 45 then readSignedNumber text start
  else if byte == 48 then
    let next := byteAt text (start + 1)
    if (next == 120 || next == 88) && isHexDigit (byteAt text (start + 2)) then readHex text start (start + 3)
    else if isAsciiDigit next then none
    else readDecimal text start 0
  else readDecimal text start 0

/-- The extra names of the reader ({lit}`aNanInfName`), in SQLite's order: the name and
whether it is an infinity. The names match with case ignored. -/
def specialNames : List (List UInt8 × Bool) :=
  [("inf", Bool.true), ("infinity", Bool.true), ("nan", Bool.false), ("qnan", Bool.false), ("snan", Bool.false)].map
    fun (name, isInfinity) => (name.toUTF8.toList, isInfinity)

/-- Read a literal at {lit}`start`: {lit}`true`, {lit}`false` or {lit}`null` not followed
by a letter or digit, else the first name of {name}`specialNames` that matches and is
not followed by a letter or digit. An infinity is the float {lit}`9e999`; a NaN is null.
The names of {name}`specialNames` are JSON5. -/
def readLiteral (text : Array UInt8) (start : Nat) : Option ScalarRead :=
  let keyword (word : String) (node : JsonNode) : Option ScalarRead :=
    let bytes := word.toUTF8.toList
    if matchesExactly text start bytes && !isAsciiAlnum (byteAt text (start + bytes.length)) then
      some ⟨node, start + bytes.length, Bool.true⟩
    else none
  let special : Option ScalarRead :=
    (specialNames.find? fun (name, _) =>
      matchesIgnoringCase text start name && !isAsciiAlnum (byteAt text (start + name.length))).map
      fun (name, isInfinity) =>
        ⟨if isInfinity then .float "9e999".toUTF8.toList else .null, start + name.length, Bool.false⟩
  match byteAt text start with
  | 116 => keyword "true" .true
  | 102 => keyword "false" .false
  | 110 => (keyword "null" .null).orElse fun _ => special
  | _ => special

/-! SQLite's JSON reader for arrays, objects and a whole text ({lit}`jsonTranslateTextToBlob`
and {lit}`jsonConvertTextToBlob` in 3.51.0). The reader accepts JSON5: comments, trailing
commas, unquoted labels, single quotes and the JSON5 numbers. Its recursion takes
explicit fuel; the fuel of {lit}`parseJsonText` is larger than the number of nested
calls that any text can need. -/

/-- The greatest nesting depth of arrays and objects ({lit}`JSON_MAX_DEPTH`). -/
def maxDepth : Nat := 1000

/-- The result of one call of the reader at a position. SQLite returns the position
after the value or a negative code; the codes for {lit}`}`, {lit}`]`, {lit}`,` and
{lit}`:` keep the position of that byte ({lit}`pParse->iErr`). -/
inductive ReadOutcome where
  /-- A value, the position after it, and whether SQLite met no JSON5 form in the value
  and the white space before it ({lit}`pParse->hasNonstd` stays clear). -/
  | value (node : JsonNode) (next : Nat) (standard : Bool)
  /-- The end of the text (code 0). -/
  | endOfInput
  /-- A syntax error (code -1). -/
  | syntaxError
  /-- A {lit}`}` at a position (code -2). -/
  | closeBrace (position : Nat)
  /-- A {lit}`]` at a position (code -3). -/
  | closeBracket (position : Nat)
  /-- A {lit}`,` at a position (code -4). -/
  | comma (position : Nat)
  /-- A {lit}`:` at a position (code -5). -/
  | colon (position : Nat)

/-- Whether every byte from {lit}`start` up to, not including, {lit}`stop` is a JSON
space byte ({name}`isJsonSpace`). SQLite skips these bytes without the JSON5 flag; any
other white space or comment goes through {lit}`json5Whitespace`, which sets it. -/
def onlyJsonSpace (text : Array UInt8) (start stop : Nat) : Bool := (slice text start stop).all isJsonSpace

/-- The outcome of a scalar reader: a value or a syntax error. {lit}`spaceStandard` tells
whether the white space before the value is standard. -/
def scalarOutcome (spaceStandard : Bool) : Option ScalarRead → ReadOutcome
  | some read => .value read.node read.next (spaceStandard && read.standard)
  | none => .syntaxError

/-- The first position at or after {lit}`position` that does not continue an unquoted
label: a label byte that does not start JSON5 white space, or a {lit}`\uXXXX` escape
(which makes the label {lit}`JSONB_TEXTJ`). The result also tells whether an escape
was seen. -/
def bareLabelEnd (text : Array UInt8) : Nat → Nat → Bool → Nat × Bool
  | 0, position, escaped => (position, escaped)
  | fuel + 1, position, escaped =>
    let byte := byteAt text position
    if isLabelPart byte && json5SpaceEnd text position == position then
      bareLabelEnd text fuel (position + 1) escaped
    else if byte == 92 && byteAt text (position + 1) == 117 && hasHexDigits text (position + 2) 4 then
      bareLabelEnd text fuel (position + 1) Bool.true
    else (position, escaped)

/-- Read an unquoted JSON5 label after the white space at {lit}`position`: it starts
with a label start byte or a {lit}`\uXXXX` escape. The payload is the label bytes as
written. -/
def readBareLabel (text : Array UInt8) (position : Nat) : Option (JsonNode × Nat) :=
  let start := json5SpaceEnd text position
  let byte := byteAt text start
  let startsEscaped := byte == 92 && byteAt text (start + 1) == 117 && hasHexDigits text (start + 2) 4
  if isLabelStart byte || startsEscaped then
    let (stop, escaped) := bareLabelEnd text (text.size + 1) (start + 1) startsEscaped
    let payload := slice text start stop
    some (if escaped then .textj payload else .text payload, stop)
  else none

/-- Whether a node can be an object label: one of the string nodes. -/
def isLabelNode (node : JsonNode) : Bool := node.labelText.isSome

mutual
/-- Read one value at {lit}`position` after JSON5 white space, at a nesting
{lit}`depth`. A {lit}`{` or {lit}`[` that would pass {name}`maxDepth` is an error. -/
def readValue (text : Array UInt8) : Nat → Nat → Nat → ReadOutcome
  | 0, _, _ => .syntaxError
  | fuel + 1, position, depth =>
    let start := json5SpaceEnd text position
    let spaceStandard := onlyJsonSpace text position start
    let byte := byteAt text start
    if byte == 123 then
      if depth + 1 > maxDepth then .syntaxError
      else readMembers text fuel (start + 1) (depth + 1) [] spaceStandard
    else if byte == 91 then
      if depth + 1 > maxDepth then .syntaxError
      else readItems text fuel (start + 1) (depth + 1) [] spaceStandard
    else if byte == 125 then .closeBrace start
    else if byte == 93 then .closeBracket start
    else if byte == 44 then .comma start
    else if byte == 58 then .colon start
    else if byte == 0 then .endOfInput
    else if byte == 34 || byte == 39 then scalarOutcome spaceStandard (readString text start)
    else if byte == 43 || byte == 45 || byte == 46 || isAsciiDigit byte then
      scalarOutcome spaceStandard (readNumber text start)
    else scalarOutcome spaceStandard (readLiteral text start)

/-- Read the next array element at {lit}`position`; {lit}`items` holds the earlier
elements in reverse order, and {lit}`standard` tells whether the array is standard so
far. A {lit}`]` here closes the array; after a comma it is a JSON5 trailing comma. -/
def readItems (text : Array UInt8) : Nat → Nat → Nat → List JsonNode → Bool → ReadOutcome
  | 0, _, _, _, _ => .syntaxError
  | fuel + 1, position, depth, items, standard =>
    match readValue text fuel position depth with
    | .closeBracket spot =>
      .value (.array items.reverse) (spot + 1) (standard && items.isEmpty && onlyJsonSpace text position spot)
    | .value node next valueStandard => readItemEnd text fuel next depth (node :: items) (standard && valueStandard)
    | .endOfInput | .syntaxError | .closeBrace _ | .comma _ | .colon _ => .syntaxError

/-- Read the separator after an array element at {lit}`position`: a comma continues,
a {lit}`]` closes the array, and anything else is an error. -/
def readItemEnd (text : Array UInt8) : Nat → Nat → Nat → List JsonNode → Bool → ReadOutcome
  | 0, _, _, _, _ => .syntaxError
  | fuel + 1, position, depth, items, standard =>
    match readValue text fuel position depth with
    | .comma spot => readItems text fuel (spot + 1) depth items (standard && onlyJsonSpace text position spot)
    | .closeBracket spot => .value (.array items.reverse) (spot + 1) (standard && onlyJsonSpace text position spot)
    | .value _ _ _ | .endOfInput | .syntaxError | .closeBrace _ | .colon _ => .syntaxError

/-- Read the next object member at {lit}`position`: a label, a colon and a value.
A {lit}`}` here closes the object; after a comma it is a JSON5 trailing comma. The
label is a string, or an unquoted JSON5 label when no value can be read there; another
value as a label is an error. -/
def readMembers (text : Array UInt8) : Nat → Nat → Nat → List (JsonNode × JsonNode) → Bool → ReadOutcome
  | 0, _, _, _, _ => .syntaxError
  | fuel + 1, position, depth, members, standard =>
    let label : Option (JsonNode × Nat × Bool) ⊕ Nat :=
      match readValue text fuel position depth with
      | .closeBrace spot => .inr spot
      | .value node next labelStandard => .inl (if isLabelNode node then some (node, next, labelStandard) else none)
      | .endOfInput | .syntaxError | .closeBracket _ | .comma _ | .colon _ =>
        .inl ((readBareLabel text position).map fun (node, next) => (node, next, Bool.false))
    match label with
    | .inr spot =>
      .value (.object members.reverse) (spot + 1) (standard && members.isEmpty && onlyJsonSpace text position spot)
    | .inl none => .syntaxError
    | .inl (some (label, next, labelStandard)) =>
      match readValue text fuel next depth with
      | .colon spot =>
        match readValue text fuel (spot + 1) depth with
        | .value node after valueStandard =>
          readMemberEnd text fuel after depth ((label, node) :: members)
            (standard && labelStandard && onlyJsonSpace text next spot && valueStandard)
        | .endOfInput | .syntaxError | .closeBrace _ | .closeBracket _ | .comma _ | .colon _ => .syntaxError
      | .value _ _ _ | .endOfInput | .syntaxError | .closeBrace _ | .closeBracket _ | .comma _ => .syntaxError

/-- Read the separator after an object member at {lit}`position`: a comma continues,
a {lit}`}` closes the object, and anything else is an error. -/
def readMemberEnd (text : Array UInt8) : Nat → Nat → Nat → List (JsonNode × JsonNode) → Bool → ReadOutcome
  | 0, _, _, _, _ => .syntaxError
  | fuel + 1, position, depth, members, standard =>
    match readValue text fuel position depth with
    | .comma spot => readMembers text fuel (spot + 1) depth members (standard && onlyJsonSpace text position spot)
    | .closeBrace spot =>
      .value (.object members.reverse) (spot + 1) (standard && onlyJsonSpace text position spot)
    | .value _ _ _ | .endOfInput | .syntaxError | .closeBracket _ | .colon _ => .syntaxError
end

/-- Read a whole JSON text as {lit}`jsonParseFuncArg` and {lit}`jsonConvertTextToBlob`
do: an empty text is malformed; one value, then only JSON5 white space up to the end
or to the first NUL byte. The reader stops at a NUL byte, so bytes after it do not
count. The result is the value and whether SQLite met no JSON5 form in the text
({lit}`pParse->hasNonstd`); {lit}`none` means malformed JSON. -/
def readJsonText (bytes : List UInt8) : Option (JsonNode × Bool) :=
  if bytes.isEmpty then none
  else
    let text := bytes.toArray
    match readValue text (4 * text.size + 8) 0 0 with
    | .value node next standard =>
      let stop := json5SpaceEnd text next
      if byteAt text stop == 0 then some (node, standard && onlyJsonSpace text next stop) else none
    | .endOfInput | .syntaxError | .closeBrace _ | .closeBracket _ | .comma _ | .colon _ => none

/-- Parse a whole JSON text ({name}`readJsonText`) to its value; {lit}`none` means
malformed JSON. -/
def parseJsonText (bytes : List UInt8) : Option JsonNode := (readJsonText bytes).map (·.1)

/-- Whether SQLite's reader accepts the text and meets no JSON5 form on the way:
{lit}`json_valid(text)` (flags 1) is 1 exactly when this is true ({lit}`jsonValidFunc`).
The JSON5 forms are white space other than the four JSON space bytes, comments,
trailing commas, unquoted labels, single quotes, JSON5 escapes and raw control bytes in
strings, JSON5 numbers, and the names of infinity and NaN. -/
def standardJson (bytes : List UInt8) : Bool := (readJsonText bytes).any (·.2)

end Belay.Sqlite.Model.Json
