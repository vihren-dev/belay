module

public import Belay.Sqlite.Model.Values.Core.Names
public import Belay.Sqlite.Model.Values.Json.Representation
import Belay.Sqlite.Model.Values.Core.Operators
import Belay.Sqlite.Model.Values.Json.Bytes
import Belay.Sqlite.Model.Values.Json.Jsonb
import Belay.Sqlite.Model.Values.Scalar.NumericText

public section

set_option doc.verso true

/-! The byte offsets of nodes in SQLite's JSONB encoding of a parsed JSON text, which the
path lookup keeps. {lit}`json_each` reports the offset of a node as its {lit}`id`
column ({lit}`jsonEachColumn` in 3.51.0), so the model must know where each node starts
in the JSONB that {lit}`jsonTranslateTextToBlob` builds. -/

namespace Belay.Sqlite.Model.Json

/-- The size of a JSONB node header for a payload of {lit}`size` bytes: 1 byte up to 11,
2 bytes up to 255, 3 bytes up to 65535, else 5 bytes. {lit}`jsonBlobAppendNode` reserves a
header and {lit}`jsonBlobChangePayloadSize` resizes it to this size when the payload of a
container is known, so the final JSONB never has a 9-byte header. -/
def jsonbHeaderSize (size : Nat) : Nat :=
  if size ≤ 11 then 1 else if size ≤ 0xff then 2 else if size ≤ 0xffff then 3 else 5

mutual
/-- The payload size of a node in JSONB: 0 for the literals, the stored bytes of a number
or a string, and the encodings of the children of an array or an object. -/
def jsonbPayloadSize : JsonNode → Nat
  | .null | .true | .false => 0
  | .int payload | .int5 payload | .float payload | .float5 payload => payload.length
  | .text payload | .textj payload | .text5 payload | .textraw payload => payload.length
  | .array items => jsonbItemsSize items
  | .object members => jsonbMembersSize members

/-- The total JSONB size of the elements of an array. -/
def jsonbItemsSize : List JsonNode → Nat
  | [] => 0
  | item :: rest => jsonbHeaderSize (jsonbPayloadSize item) + jsonbPayloadSize item + jsonbItemsSize rest

/-- The total JSONB size of the members of an object: each label and each value. -/
def jsonbMembersSize : List (JsonNode × JsonNode) → Nat
  | [] => 0
  | (label, value) :: rest =>
    jsonbHeaderSize (jsonbPayloadSize label) + jsonbPayloadSize label +
      jsonbHeaderSize (jsonbPayloadSize value) + jsonbPayloadSize value + jsonbMembersSize rest
end

/-- The JSONB size of a node: its header and its payload. -/
def jsonbSize (node : JsonNode) : Nat := jsonbHeaderSize (jsonbPayloadSize node) + jsonbPayloadSize node

/-- The offset of the first child of a container that starts at {lit}`offset`: the
offset after its header. -/
def jsonbChildrenStart (node : JsonNode) (offset : Nat) : Nat :=
  offset + jsonbHeaderSize (jsonbPayloadSize node)

/-- A node found by a path lookup, with its JSONB offset, and the offset of its label
when the last path step selected an object member ({lit}`JsonParse.iLabel`). -/
structure LocatedNode where
  /-- The node that the path selects. -/
  node : JsonNode
  /-- The JSONB offset of the node. -/
  offset : Nat
  /-- The JSONB offset of the label before the node, when the node is a member value. -/
  labelOffset : Option Nat

/-- The offset of element {lit}`index` of an array whose children start at
{lit}`offset`. -/
def jsonbItemOffset (items : List JsonNode) (index : Nat) (offset : Nat) : Nat :=
  offset + jsonbItemsSize (items.take index)

/-! SQLite's JSON path lookup ({lit}`jsonLookupStep` in 3.51.0) without edits, the one
walker of {lit}`json_extract`, the arrow operators and {lit}`json_each`. It keeps the JSONB
offsets of the node it finds, which {lit}`json_each` reports. The path
is the text after the {lit}`$`: steps {lit}`.label`, {lit}`."label"`, {lit}`[N]`,
{lit}`[#]` and {lit}`[#-N]`. The lookup checks a step only when it reaches it, so a step
that does not fit the node gives "not found" before the rest of the path is checked. -/

/-- The result of a path lookup. -/
inductive LookupResult where
  /-- The node that the path selects, with its JSONB offsets. -/
  | found (located : LocatedNode)
  /-- No node at the path ({lit}`JSON_LOOKUP_NOTFOUND`). -/
  | notFound
  /-- The path has bad syntax ({lit}`JSON_LOOKUP_PATHERROR`). -/
  | pathError
  /-- The JSON is malformed ({lit}`JSON_LOOKUP_ERROR`); a parsed text never gives it. -/
  | malformed

/-- The position of the closing quote of a quoted label that starts after the quote at
{lit}`position`, or of the NUL byte that ends the path. A backslash skips the next byte. -/
def quotedLabelEnd (path : Array UInt8) : Nat → Nat → Nat
  | 0, position => position
  | fuel + 1, position =>
    let byte := byteAt path position
    if byte == 0 || byte == 34 then position
    else if byte == 92 && byteAt path (position + 1) != 0 then quotedLabelEnd path fuel (position + 2)
    else quotedLabelEnd path fuel (position + 1)

/-- The position of the {lit}`.`, {lit}`[` or NUL byte that ends an unquoted label. -/
def plainLabelEnd (path : Array UInt8) : Nat → Nat → Nat
  | 0, position => position
  | fuel + 1, position =>
    let byte := byteAt path position
    if byte == 0 || byte == 46 || byte == 91 then position else plainLabelEnd path fuel (position + 1)

/-- Read decimal digits into a 32-bit value that wraps as C's {lit}`u32` does: the value
and the position after the digits. -/
def readIndexDigits (path : Array UInt8) : Nat → Nat → UInt32 → UInt32 × Nat
  | 0, position, value => (value, position)
  | fuel + 1, position, value =>
    let byte := byteAt path position
    if isAsciiDigit byte then readIndexDigits path fuel (position + 1) (value * 10 + (byte - 48).toUInt32)
    else (value, position)

/-- The label of a {lit}`.` step after the dot at {lit}`position`: the key bytes, whether
they have no escapes, and the position after the label; {lit}`none` for an unclosed
quote or an empty unquoted label. -/
def readPathLabel (path : Array UInt8) (position : Nat) : Option (List UInt8 × Bool × Nat) :=
  let fuel := path.size + 1
  if byteAt path position == 34 then
    let close := quotedLabelEnd path fuel (position + 1)
    if byteAt path close == 0 then none
    else
      let key := slice path (position + 1) close
      some (key, !key.contains 92, close + 1)
  else
    let stop := plainLabelEnd path fuel position
    if stop == position then none else some (slice path position stop, Bool.true, stop)

/-- The array index of a {lit}`[` step at {lit}`position` for an array of {lit}`count`
elements: the index and the position of the closing {lit}`]`. {lit}`[#]` is the count
and {lit}`[#-N]` the count minus N. The outer {lit}`none` is a path error; the inner
{lit}`none` is an index before the first element. -/
def readPathIndex (path : Array UInt8) (position count : Nat) : Option (Option (UInt32 × Nat)) :=
  let fuel := path.size + 1
  let (index, stop) := readIndexDigits path fuel (position + 1) 0
  if stop ≥ position + 2 && byteAt path stop == 93 then some (some (index, stop))
  else if byteAt path (position + 1) == 35 then
    let total := UInt32.ofNat count
    if byteAt path (position + 2) == 45 && isAsciiDigit (byteAt path (position + 3)) then
      let (back, stop) := readIndexDigits path fuel (position + 3) 0
      if back > total then some none
      else if byteAt path stop == 93 then some (some (total - back, stop)) else none
    else if byteAt path (position + 2) == 93 then some (some (total, position + 2)) else none
  else none

/-- The first member whose label equals the key, with the offsets of its label and its
value when the members start at {lit}`offset`: {lit}`none` when no label matches, and
{lit}`some none` for a label that is not a string. -/
def findMember (key : List UInt8) (rawKey : Bool) :
    List (JsonNode × JsonNode) → Nat → Option (Option (Nat × Nat × JsonNode))
  | [], _ => none
  | (label, value) :: rest, offset =>
    match label.labelText with
    | none => some none
    | some (text, rawLabel) =>
      if labelsMatch key rawKey text rawLabel then some (some (offset, offset + jsonbSize label, value))
      else findMember key rawKey rest (offset + jsonbSize label + jsonbSize value)

/-- Follow the path from {lit}`position` in a located node ({lit}`jsonLookupStep`), and
keep the JSONB offsets. The path ends at its first NUL byte. A label step on a node that
is not an object, or an index step on a node that is not an array, gives
{lit}`notFound`. -/
def lookupStep (path : Array UInt8) : Nat → Nat → LocatedNode → LookupResult
  | 0, _, _ => .pathError
  | fuel + 1, position, located =>
    let byte := byteAt path position
    if byte == 0 then .found located
    else if byte == 46 then
      match readPathLabel path (position + 1) with
      | none => .pathError
      | some (key, rawKey, next) =>
        match located.node with
        | .object members =>
          match findMember key rawKey members (jsonbChildrenStart located.node located.offset) with
          | none => .notFound
          | some none => .malformed
          | some (some (labelOffset, valueOffset, value)) =>
            lookupStep path fuel next ⟨value, valueOffset, some labelOffset⟩
        | .null | .true | .false | .int _ | .int5 _ | .float _ | .float5 _ | .text _ | .textj _ | .text5 _
        | .textraw _ | .array _ => .notFound
    else if byte == 91 then
      match located.node with
      | .array items =>
        match readPathIndex path position items.length with
        | none => .pathError
        | some none => .notFound
        | some (some (index, close)) =>
          match items[index.toNat]? with
          | some item =>
            let offset := jsonbItemOffset items index.toNat (jsonbChildrenStart located.node located.offset)
            lookupStep path fuel (close + 1) ⟨item, offset, none⟩
          | none => .notFound
      | .null | .true | .false | .int _ | .int5 _ | .float _ | .float5 _ | .text _ | .textj _ | .text5 _
      | .textraw _ | .object _ => .notFound
    else .pathError

/-- Look up a path text from a position in a whole document, whose root is at JSONB
offset 0: {lit}`lookupStep` with fuel for every step. -/
def lookupPath (path : List UInt8) (position : Nat) (root : JsonNode) : LookupResult :=
  lookupStep path.toArray (path.length + 2) position ⟨root, 0, none⟩

/-! The SQL functions {lit}`json_extract`, {lit}`->` and {lit}`->>` ({lit}`jsonExtractFunc`
in 3.51.0) on TEXT, INTEGER, REAL and NULL arguments. The JSON argument is parsed first;
then each path is looked up in order, and the first error or NULL path ends the call. -/

open Belay.Sqlite.Model

/-- The text of an SQL value as {lit}`sqlite3_value_text` gives it: the decimal digits of
an INTEGER, {name}`realText` of a REAL, the bytes of TEXT and BLOB, and {lit}`none` for
NULL. -/
def valueText : Value → Option (List UInt8)
  | .null => none
  | .integer value => some (toString value).toUTF8.toList
  | .real bits => some (realText (Float.ofBits bits))
  | .text bytes | .blob bytes => some bytes

/-- The bytes of a text up to its first NUL byte, as a C string reads them. -/
def cString (bytes : List UInt8) : List UInt8 := bytes.takeWhile (· != 0)

/-- Parse JSON text, or the error {lit}`malformed JSON`. -/
def parseTextArgument (bytes : List UInt8) : Except JsonError (Option JsonNode) :=
  match parseJsonText bytes with
  | some node => .ok (some node)
  | none => .error .malformed

/-- Parse the JSON argument ({lit}`jsonParseFuncArg`): {lit}`none` for NULL; for a BLOB, the
tree of JSONB that the model reads ({name}`readBlob`), the text of a BLOB that is not JSONB,
and {lit}`blobArgument` for JSONB that the model does not describe; else the tree of the
value's text, or an error for malformed text. -/
def parseJsonArgument (json : Value) : Except JsonError (Option JsonNode) :=
  match json with
  | .null => .ok none
  | .blob bytes => match readBlob bytes with
    | .tree node => .ok (some node)
    | .notJsonb => parseTextArgument bytes
    | .undescribed => .error .blobArgument
  | .integer _ | .real _ | .text _ => parseTextArgument ((valueText json).getD [])

/-- Convert a lookup result for a path text into a node, {lit}`none` for "not found",
or the error of {lit}`jsonExtractFunc`. -/
def lookupOutcome (path : List UInt8) : LookupResult → Except JsonError (Option JsonNode)
  | .found located => .ok (some located.node)
  | .notFound => .ok none
  | .malformed => .error .malformed
  | .pathError => .error (.badPath path)

/-- Look up a full path text, which must start with {lit}`$`, as {lit}`json_extract`
does. -/
def lookupFullPath (node : JsonNode) (pathBytes : List UInt8) : Except JsonError (Option JsonNode) :=
  let path := cString pathBytes
  if path.head? == some 36 then lookupOutcome path (lookupPath path 1 node)
  else .error (.badPath path)

/-- Whether every byte is an ASCII letter, a digit or {lit}`_` ({lit}`jsonAllAlphanum`);
true for empty text. -/
def isAllAlphanumeric (bytes : List UInt8) : Bool := bytes.all fun byte => isAsciiAlnum byte || byte == 95

/-- The path that an arrow operator looks up for a right operand that does not start
with {lit}`$`: an INTEGER N is {lit}`[N]`, or {lit}`[#N]` when negative; a label of
letters, digits and {lit}`_` is {lit}`.label`; text like {lit}`[...]` stays; other text
is a quoted label. -/
def abbreviatedPath (isInteger : Bool) (path : List UInt8) : List UInt8 :=
  if isInteger then [91] ++ (if path.head? == some 45 then [35] else []) ++ path ++ [93]
  else if isAllAlphanumeric path then 46 :: path
  else if path.head? == some 91 && path.length ≥ 3 && path.getLast? == some 93 then path
  else [46, 34] ++ path ++ [34]

/-- Look up the right operand of {lit}`->` or {lit}`->>` (the {lit}`JSON_ABPATH` form): a
full path when it starts with {lit}`$`, else {name}`abbreviatedPath`. A bad path error
reports the operand text. -/
def lookupArrowPath (node : JsonNode) (operand : Value) (pathBytes : List UInt8) :
    Except JsonError (Option JsonNode) :=
  let path := cString pathBytes
  if path.head? == some 36 then lookupOutcome path (lookupPath path 1 node)
  else
    let isInteger := match operand with
      | .integer _ => Bool.true
      | .null | .real _ | .text _ | .blob _ => Bool.false
    lookupOutcome path (lookupPath (abbreviatedPath isInteger path) 0 node)

/-- The JSON array text of the renderings of several paths; {lit}`null` for a path that
selects nothing. A NULL path makes the whole result NULL. -/
def extractSeveral (node : JsonNode) : List Value → List (List UInt8) → Except JsonError Value
  | [], parts => .ok (.text ([91] ++ (List.intercalate [44] parts.reverse) ++ [93]))
  | path :: rest, parts =>
    match valueText path with
    | none => .ok .null
    | some pathBytes =>
      match lookupFullPath node pathBytes with
      | .error error => .error error
      | .ok selected =>
        let part := match selected with
          | some found => renderNode found
          | none => "null".toUTF8.toList
        extractSeveral node rest (part :: parts)

/-- {lit}`json_extract(json, paths...)` with SQL values as arguments. With no path the
result is NULL and the JSON is not read. With one path, the SQL value of the selected
node, or NULL; with more, the JSON array text of the selected nodes. -/
def extract (json : Value) (paths : List Value) : Except JsonError Value :=
  match paths with
  | [] => .ok .null
  | [path] =>
    match parseJsonArgument json with
    | .error error => .error error
    | .ok none => .ok .null
    | .ok (some node) =>
      match valueText path with
      | none => .ok .null
      | some pathBytes =>
        match lookupFullPath node pathBytes with
        | .error error => .error error
        | .ok none => .ok .null
        | .ok (some found) => sqlValueOfNode found
  | _ :: _ :: _ =>
    match parseJsonArgument json with
    | .error error => .error error
    | .ok none => .ok .null
    | .ok (some node) => extractSeveral node paths []

/-- Whether {lit}`json_extract` with one path gives SQLite's JSON subtype: when the path selects
an array or an object, which it returns as JSON text; false when it fails or selects another
node or nothing. -/
def extractGivesJson (json path : Value) : Bool :=
  match parseJsonArgument json, valueText path with
  | .ok (some node), some pathBytes => match lookupFullPath node pathBytes with
    | .ok (some (.array _)) | .ok (some (.object _)) => true
    | .ok (some _) | .ok none | .error _ => false
  | .ok (some _), none | .ok none, _ | .error _, _ => false

/-- Select the node of an arrow operator: parse the JSON, then look up the operand;
{lit}`none` for a NULL argument or no node. -/
def arrowSelect (json : Value) (path : Value) : Except JsonError (Option JsonNode) :=
  match parseJsonArgument json with
  | .error error => .error error
  | .ok none => .ok none
  | .ok (some node) =>
    match valueText path with
    | none => .ok none
    | some pathBytes => lookupArrowPath node path pathBytes

/-- {lit}`json -> path`: the minified JSON text of the selected node, or NULL. -/
def arrowJson (json : Value) (path : Value) : Except JsonError Value :=
  match arrowSelect json path with
  | .error error => .error error
  | .ok none => .ok .null
  | .ok (some found) => .ok (.text (renderNode found))

/-- {lit}`json ->> path`: the SQL value of the selected node, or NULL. -/
def arrowValue (json : Value) (path : Value) : Except JsonError Value :=
  match arrowSelect json path with
  | .error error => .error error
  | .ok none => .ok .null
  | .ok (some found) => sqlValueOfNode found

/-- The bytes of a path in SQLite's {lit}`%Q` quoting: in single quotes, with each single
quote doubled. -/
def quoteSqlText (bytes : List UInt8) : List UInt8 :=
  39 :: (bytes.flatMap fun byte => if byte == 39 then [39, 39] else [byte]) ++ [39]

/-- The error message that SQLite reports, or {lit}`none` for a BLOB argument or an error
position, which the model does not describe. -/
def JsonError.message? : JsonError → Option (List UInt8)
  | .malformed => some "malformed JSON".toUTF8.toList
  | .badPath path => some ("bad JSON path: ".toUTF8.toList ++ quoteSqlText path)
  | .blobArgument => none
  | .blobValue => some "JSON cannot hold BLOB values".toUTF8.toList
  | .badFlags => some "FLAGS parameter to json_valid() must be between 1 and 15".toUTF8.toList
  | .objectArgumentCount => some "json_object() requires an even number of arguments".toUTF8.toList
  | .labelNotText => some "json_object() labels must be TEXT".toUTF8.toList
  | .editArgumentCount name => some ("json_".toUTF8.toList ++ name ++ "() needs an odd number of arguments".toUTF8.toList)
  | .unmodeledPosition => none

/-! The SQL function {lit}`json_valid(json [, flags])` (ADR 0012, amendment 5, slice 6c;
{lit}`jsonValidFunc` in 3.51.0) on TEXT, INTEGER, REAL and NULL arguments. The flags are
bits: 1 accepts RFC 8259 JSON text, 2 also JSON5 text, and 4 and 8 JSONB, which a text
argument never is. The function never fails on malformed JSON; it gives 0. A BLOB that is
JSONB by SQLite's quick check ({lit}`isJsonb`) gives 1 with flag 4, the full check
({lit}`jsonbValid`) with flag 8 and else 0; any other BLOB is read as text. -/

/-- The integer value of the flags argument, as {lit}`sqlite3_value_int64` gives it: an
INTEGER as it is, a REAL truncated toward zero and saturated ({name}`realToI64`), the
leading integer of TEXT or of the bytes of a BLOB ({name}`atoi64`, so {lit}`'1e2'` is 1),
and 0 for NULL. -/
def flagsValue : Value → Int
  | .integer value => value
  | .real bits => realToI64 (Float.ofBits bits)
  | .text bytes | .blob bytes => (atoi64 bytes).1
  | .null => 0

/-- Whether SQLite accepts the flags of {lit}`json_valid`: 1 to 15, the values of its four
flag bits; any other value is the error {lit}`FLAGS parameter to json_valid() must be
between 1 and 15`. -/
def flagsAccepted (flags : Int) : Bool := 1 ≤ flags && flags ≤ 15

/-- Whether a text argument is valid JSON for the flags: false when the flags accept no
text (bits 1 and 2 clear) or the text is malformed; true for standard JSON (the flag of
{name}`readJsonText`, as in {name}`standardJson`); and true for JSON5 text only with
bit 2. -/
def textValid (flags : Int) (bytes : List UInt8) : Bool :=
  if flags % 4 == 0 then Bool.false
  else match readJsonText bytes with
    | none => Bool.false
    | some (_, standard) => standard || flags / 2 % 2 == 1

/-- {lit}`json_valid(json, flags)`: the flags error for flags that SQLite does not accept
({name}`flagsAccepted`), checked first; then NULL for a NULL argument, and 1 or 0 for a text, INTEGER or REAL argument,
read as its text, and for a BLOB as the module documentation says. -/
def jsonValid (json flags : Value) : Except JsonError Value :=
  let flags := flagsValue flags
  if !flagsAccepted flags then .error .badFlags
  else match json with
    | .null => .ok .null
    | .blob bytes =>
      if isJsonb bytes then
        .ok (.integer (if flags / 4 % 2 == 1 then 1
          else if flags / 8 % 2 == 1 && jsonbValid bytes.toArray (jsonbFuel bytes.toArray) 0 bytes.length 1 then 1
          else 0))
      else .ok (.integer (if textValid flags bytes then 1 else 0))
    | .integer _ | .real _ | .text _ =>
      .ok (.integer (if (valueText json).any (textValid flags ·) then 1 else 0))

end Belay.Sqlite.Model.Json
