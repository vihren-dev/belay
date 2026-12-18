module

public import Belay.Sqlite.Model.Values.Core.Names
import Belay.Sqlite.Model.Values.Json.Bytes
import Belay.Sqlite.Model.Values.Scalar.Arithmetic
import Belay.Sqlite.Model.Values.Scalar.NumericText

public section

set_option doc.verso true

/-! The parse tree of a JSON text and the errors of the JSON functions. The tree has the
node types of SQLite's binary JSON format (JSONB, SQLite 3.51.0 {lit}`JSONB_NULL` to
{lit}`JSONB_OBJECT`) with their payload bytes, because SQLite renders a node and converts
it to an SQL value from its type and its payload. -/

namespace Belay.Sqlite.Model.Json

/-- A node of a parsed JSON text, as SQLite stores it in JSONB. A scalar node keeps
its payload: the bytes of the source text that SQLite copies into the node. -/
inductive JsonNode where
  /-- The literal {lit}`null` ({lit}`JSONB_NULL`); also the JSON5 {lit}`NaN`. -/
  | null
  /-- The literal {lit}`true` ({lit}`JSONB_TRUE`). -/
  | true
  /-- The literal {lit}`false` ({lit}`JSONB_FALSE`). -/
  | false
  /-- A decimal integer in canonical JSON form ({lit}`JSONB_INT`), for example
  {lit}`-12`. A JSON5 leading plus sign is not part of the payload. -/
  | int (payload : List UInt8)
  /-- A hexadecimal JSON5 integer ({lit}`JSONB_INT5`), for example {lit}`0x1F`. -/
  | int5 (payload : List UInt8)
  /-- A number with a fraction or an exponent in canonical JSON form
  ({lit}`JSONB_FLOAT`), for example {lit}`1.50`. JSON5 infinities are {lit}`9e999`. -/
  | float (payload : List UInt8)
  /-- A JSON5 number with no digit on one side of the point ({lit}`JSONB_FLOAT5`),
  for example {lit}`.5` or {lit}`5.`. -/
  | float5 (payload : List UInt8)
  /-- A string with no escapes ({lit}`JSONB_TEXT`); the payload is the bytes between
  the quotes. -/
  | text (payload : List UInt8)
  /-- A string with canonical JSON escapes only ({lit}`JSONB_TEXTJ`). -/
  | textj (payload : List UInt8)
  /-- A string with JSON5 escapes, raw control bytes or a raw double quote
  ({lit}`JSONB_TEXT5`). -/
  | text5 (payload : List UInt8)
  /-- SQL text that needs escapes in JSON ({lit}`JSONB_TEXTRAW`). The reader never
  makes it; the JSON functions that store SQL text in JSON do. -/
  | textraw (payload : List UInt8)
  /-- An array with its elements in order ({lit}`JSONB_ARRAY`). -/
  | array (items : List JsonNode)
  /-- An object with its members in order ({lit}`JSONB_OBJECT`): pairs of a label node
  and a value node. Duplicate labels stay. -/
  | object (members : List (JsonNode × JsonNode))
  deriving Repr, Inhabited

/-- A run-time error of a JSON function. -/
inductive JsonError where
  /-- The error {lit}`malformed JSON`. -/
  | malformed
  /-- The error {lit}`bad JSON path: '%s'`, with the path text that SQLite reports. -/
  | badPath (path : List UInt8)
  /-- A JSONB argument that the model does not describe: it passes SQLite's quick check but
  is not valid, or not in the encoding that SQLite's encoder gives. -/
  | blobArgument
  /-- The error {lit}`JSON cannot hold BLOB values`, of a BLOB value that is not JSONB. -/
  | blobValue
  /-- The error {lit}`FLAGS parameter to json_valid() must be between 1 and 15`. -/
  | badFlags
  /-- The error {lit}`json_object() requires an even number of arguments`. -/
  | objectArgumentCount
  /-- The error {lit}`json_object() labels must be TEXT`. -/
  | labelNotText
  /-- The error {lit}`json_NAME() needs an odd number of arguments` of {lit}`json_set`,
  {lit}`json_insert` or {lit}`json_replace`, with the name after {lit}`json_`. -/
  | editArgumentCount (name : List UInt8)
  /-- The error position of malformed JSON text, which the model does not describe. -/
  | unmodeledPosition
  deriving Repr, DecidableEq

/-- The label text of an object member and whether it has no escapes, as
{lit}`jsonLookupStep` reads it: {lit}`none` for a node that is not a string, which
SQLite reports as malformed JSONB. -/
def JsonNode.labelText : JsonNode → Option (List UInt8 × Bool)
  | .text payload | .textraw payload => some (payload, Bool.true)
  | .textj payload | .text5 payload => some (payload, Bool.false)
  | .null | .true | .false | .int _ | .int5 _ | .float _ | .float5 _ | .array _ | .object _ => none

/-! SQLite's rendering of a JSON node as minified JSON text ({lit}`jsonTranslateBlobToText`
in 3.51.0). Canonical numbers and strings keep their source bytes; JSON5 numbers and
strings become canonical JSON. A node that the reader makes never sets the
{lit}`JSTRING_MALFORMED` flag, so the model has no rendering error. -/

/-- The lowercase hexadecimal digit of a value below 16. -/
def hexDigitByte (value : Nat) : UInt8 := ("0123456789abcdef".toUTF8.toList).getD value 48

/-- The escape of a control byte ({lit}`jsonAppendControlChar`): {lit}`\b`, {lit}`\t`,
{lit}`\n`, {lit}`\f` and {lit}`\r`, else {lit}`\u00XX` with lowercase digits. -/
def controlEscape (byte : UInt8) : List UInt8 :=
  if byte == 8 then [92, 98] else if byte == 9 then [92, 116] else if byte == 10 then [92, 110]
  else if byte == 12 then [92, 102] else if byte == 13 then [92, 114]
  else [92, 117, 48, 48, hexDigitByte (byte.toNat / 16), hexDigitByte (byte.toNat % 16)]

/-- The body of SQL text quoted as a JSON string ({lit}`jsonAppendString`): a backslash
before {lit}`"` and {lit}`\`, the escape of a control byte, other bytes as they are. -/
def escapeSqlText : List UInt8 → List UInt8
  | [] => []
  | byte :: rest =>
    if byte == 34 || byte == 92 then 92 :: byte :: escapeSqlText rest
    else if byte < 0x20 then controlEscape byte ++ escapeSqlText rest
    else byte :: escapeSqlText rest

/-- The body of a JSON5 string as canonical JSON (the {lit}`JSONB_TEXT5` case): a raw
{lit}`"` and raw control bytes get escapes; {lit}`\'` becomes {lit}`'`; {lit}`\v`,
{lit}`\0` and {lit}`\xXX` become {lit}`\u` escapes; line continuations are removed;
other escapes stay as written. -/
def renderText5Body : List UInt8 → List UInt8
  | [] => []
  | 92 :: 39 :: rest => 39 :: renderText5Body rest
  | 92 :: 118 :: rest => "\\u000b".toUTF8.toList ++ renderText5Body rest
  | 92 :: 120 :: high :: low :: rest => "\\u00".toUTF8.toList ++ [high, low] ++ renderText5Body rest
  | 92 :: 48 :: rest => "\\u0000".toUTF8.toList ++ renderText5Body rest
  | 92 :: 13 :: 10 :: rest => renderText5Body rest
  | 92 :: 13 :: rest => renderText5Body rest
  | 92 :: 10 :: rest => renderText5Body rest
  | 92 :: 0xe2 :: 0x80 :: last :: rest =>
    if last == 0xa8 || last == 0xa9 then renderText5Body rest
    else [92, 0xe2] ++ renderText5Body (0x80 :: last :: rest)
  | 92 :: escape :: rest => [92, escape] ++ renderText5Body rest
  | byte :: rest =>
    if byte == 34 then [92, 34] ++ renderText5Body rest
    else if byte < 0x20 then controlEscape byte ++ renderText5Body rest
    else byte :: renderText5Body rest

/-- Read hexadecimal digits as {lit}`JSONB_INT5` rendering does: the value, and whether
a digit came when the value already used its top four bits. The value wraps at 64
bits; after an overflow the digits do not change it. -/
def hexAccumulate : List UInt8 → UInt64 → Bool → UInt64 × Bool
  | [], value, overflow => (value, overflow)
  | digit :: rest, value, overflow =>
    if value >>> 60 != 0 then hexAccumulate rest value Bool.true
    else hexAccumulate rest (value * 16 + (hexValue digit).toUInt64) overflow

/-- The decimal text of a hexadecimal JSON5 integer (the {lit}`JSONB_INT5` case): the
sign, then the value in decimal, or {lit}`9.0e999` when it has more than 64 bits. -/
def renderInt5 (payload : List UInt8) : List UInt8 :=
  let (sign, digits) : List UInt8 × List UInt8 := match payload with
    | 45 :: rest => ([45], rest.drop 2)
    | rest => ([], rest.drop 2)
  let (value, overflow) := hexAccumulate digits 0 Bool.false
  sign ++ (if overflow then "9.0e999".toUTF8.toList else (toString value.toNat).toUTF8.toList)

/-- The fraction bytes of a JSON5 float with a zero after a point that no digit
follows. -/
def renderFloat5Digits : List UInt8 → List UInt8
  | [] => []
  | 46 :: rest =>
    match rest with
    | next :: _ => if isAsciiDigit next then 46 :: renderFloat5Digits rest else 46 :: 48 :: renderFloat5Digits rest
    | [] => [46, 48]
  | byte :: rest => byte :: renderFloat5Digits rest

/-- The canonical text of a JSON5 float (the {lit}`JSONB_FLOAT5` case): a zero before a
point that starts the number, and a zero after a point that no digit follows. -/
def renderFloat5 (payload : List UInt8) : List UInt8 :=
  let (sign, body) : List UInt8 × List UInt8 := match payload with
    | 45 :: rest => ([45], rest)
    | rest => ([], rest)
  let lead : List UInt8 := match body with
    | 46 :: _ => [48]
    | _ => []
  sign ++ lead ++ renderFloat5Digits body

/-- A string body between double quotes. -/
def quoted (body : List UInt8) : List UInt8 := 34 :: body ++ [34]

mutual
/-- The minified JSON text of a node: the source bytes of canonical numbers and strings,
JSON5 forms made canonical, and arrays and objects without white space. -/
def renderNode : JsonNode → List UInt8
  | .null => "null".toUTF8.toList
  | .true => "true".toUTF8.toList
  | .false => "false".toUTF8.toList
  | .int payload | .float payload => payload
  | .int5 payload => renderInt5 payload
  | .float5 payload => renderFloat5 payload
  | .text payload | .textj payload => quoted payload
  | .text5 payload => quoted (renderText5Body payload)
  | .textraw payload => quoted (escapeSqlText payload)
  | .array items => 91 :: renderItems items ++ [93]
  | .object members => 123 :: renderMembers members ++ [125]

/-- The elements of an array, separated by commas. -/
def renderItems : List JsonNode → List UInt8
  | [] => []
  | [item] => renderNode item
  | item :: rest => renderNode item ++ 44 :: renderItems rest

/-- The members of an object as {lit}`label:value`, separated by commas. -/
def renderMembers : List (JsonNode × JsonNode) → List UInt8
  | [] => []
  | [(label, value)] => renderNode label ++ 58 :: renderNode value
  | (label, value) :: rest => renderNode label ++ 58 :: renderNode value ++ 44 :: renderMembers rest
end

/-! The SQL value of a JSON node ({lit}`jsonReturnFromBlob` in 3.51.0, text mode): an
integer, a REAL by SQLite's own {lit}`sqlite3AtoF`, text with its escapes decoded, or
the JSON text of an array or an object. -/

open Belay.Sqlite.Model

/-- The digits and the end of a hexadecimal integer after {lit}`0x` and its leading
zeros: the value modulo {lit}`2^64` and the digit count. -/
def hexIntegerDigits : List UInt8 → Nat → Nat → Nat × Nat × List UInt8
  | byte :: rest, value, count =>
    if isHexDigit byte then hexIntegerDigits rest ((value * 16 + (hexValue byte).toNat) % 2 ^ 64) (count + 1)
    else (value, count, byte :: rest)
  | [], value, count => (value, count, [])

/-- SQLite's {lit}`sqlite3DecOrHexToI64`: the signed 64-bit value and the code. The code
is 0 when the integer fits, 1 with text after it, 2 when it is too large and 3 for
{lit}`9223372036854775808`. A hexadecimal integer of 16 digits can give a negative
value; one of more than 16 significant digits has code 2. -/
def decOrHexToI64 (bytes : List UInt8) : Int × Int :=
  match bytes with
  | 48 :: marker :: rest =>
    if marker == 120 || marker == 88 then
      let (value, count, tail) := hexIntegerDigits (rest.dropWhile (· == 48)) 0 0
      let signed : Int := if value ≥ 2 ^ 63 then (value : Int) - 2 ^ 64 else value
      (signed, if count > 16 then 2 else if !tail.isEmpty then 1 else 0)
    else atoi64 bytes
  | _ => atoi64 bytes

/-- The REAL that {lit}`sqlite3AtoF` reads from a whole number payload, or malformed JSON
when the payload is not a whole number. -/
def payloadReal (payload : List UInt8) : Except JsonError Value :=
  let (value, code) := atof payload
  if code ≤ 0 then .error .malformed else .ok (realValue value)

/-- The SQL value of an integer payload (the {lit}`JSONB_INT` and {lit}`JSONB_INT5` case):
an INTEGER when it fits in 64 bits, the smallest integer for
{lit}`-9223372036854775808`, else the REAL of the whole payload. A hexadecimal value with
the top bit set is the unsigned value as a REAL. -/
def integerValue (payload : List UInt8) : Except JsonError Value :=
  let (negative, digits) := match payload with
    | 45 :: rest => (Bool.true, rest)
    | rest => (Bool.false, rest)
  if digits.isEmpty then .error .malformed
  else
    let (value, code) := decOrHexToI64 digits
    if code == 0 then
      if value < 0 then
        let magnitude := (UInt64.ofInt value).toFloat
        .ok (realValue (if negative then -magnitude else magnitude))
      else .ok (.integer (if negative then -value else value))
    else if code == 3 && negative then .ok (.integer (-(2 ^ 63)))
    else if code == 1 then .error .malformed
    else payloadReal payload

/-- The SQL value of a node: NULL, 1 and 0 for the literals, a number, decoded text, or
the minified JSON text of an array or an object. -/
def sqlValueOfNode (node : JsonNode) : Except JsonError Value :=
  match node with
  | .null => .ok .null
  | .true => .ok (.integer 1)
  | .false => .ok (.integer 0)
  | .int payload | .int5 payload => integerValue payload
  | .float payload | .float5 payload => if payload.isEmpty then .error .malformed else payloadReal payload
  | .text payload | .textraw payload => .ok (.text payload)
  | .textj payload | .text5 payload => .ok (.text (unescapeString payload))
  | .array _ | .object _ => .ok (.text (renderNode node))

end Belay.Sqlite.Model.Json
