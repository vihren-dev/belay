module

public import Belay.Sqlite.Model.Values.Core.Functions
public import Belay.Sqlite.Model.Values.Core.Names
public import Belay.Sqlite.Model.Values.Json.Paths
public import Belay.Sqlite.Model.Values.Json.Representation
import Belay.Sqlite.Model.Values.Json.Jsonb

public section

set_option doc.verso true

namespace Belay.Sqlite.Model

/-- Whether SQLite accepts the number of arguments of a JSON function: one or more for
{lit}`json_extract`, exactly two for {lit}`->` and {lit}`->>`, one or two for
{lit}`json_type`, {lit}`json_valid`, {lit}`json_array_length` and {lit}`json_pretty`, exactly one
for {lit}`json`, {lit}`json_quote` and {lit}`json_error_position`, exactly two for
{lit}`json_patch`, and any number for {lit}`json_array`, {lit}`json_object` and the edit
functions, whose own checks follow when they run; each {lit}`jsonb_*` function as its
{lit}`json_*` form. -/
def Resolved.JsonFunction.accepts : Resolved.JsonFunction → Nat → Bool
  | .extract, count | .jsonbExtract, count => count ≥ 1
  | .arrowJson, count | .arrowValue, count | .patch, count | .jsonbPatch, count => count == 2
  | .typeName, count | .valid, count | .arrayLength, count | .pretty, count => count == 1 || count == 2
  | .json, count | .quote, count | .errorPosition, count | .jsonb, count => count == 1
  | .array, _ | .object, _ | .set, _ | .insert, _ | .replace, _ | .remove, _ | .jsonbArray, _ | .jsonbObject, _
  | .jsonbSet, _ | .jsonbInsert, _ | .jsonbReplace, _ | .jsonbRemove, _ => true

end Belay.Sqlite.Model

/-! The JSON functions that a resolved expression calls (ADR 0012, amendment 5, slices 6b
and 6c; ADR 0015, slice 3). -/

namespace Belay.Sqlite.Model.Resolved

/-- Whether a call of the function gives a value with SQLite's JSON subtype whatever it
selects: {lit}`json`, {lit}`->`, {lit}`json_quote`, {lit}`json_array`, {lit}`json_object` and the edit
functions. {lit}`json_extract` gives it only for an array or an object, or with two or more
paths, which evaluation decides; the other functions give plain values, and a {lit}`jsonb_*`
function gives a BLOB without the subtype. -/
def JsonFunction.givesJson : JsonFunction → Bool
  | .json | .arrowJson | .quote | .array | .object | .set | .insert | .replace | .remove | .patch => true
  | .extract | .arrowValue | .typeName | .valid | .arrayLength | .pretty | .errorPosition | .jsonb | .jsonbExtract
  | .jsonbArray | .jsonbObject | .jsonbSet | .jsonbInsert | .jsonbReplace | .jsonbRemove | .jsonbPatch => false

/-- The positions of the arguments that the function writes as SQL values, whose JSON subtype
decides whether they are JSON or text ({lit}`jsonAppendSqlValue`, {lit}`jsonFunctionArgToBlob`): every
argument of {lit}`json_quote` and {lit}`json_array`, the values of {lit}`json_object`, and the values
after each path of the edit functions; none for the other functions. -/
def JsonFunction.valuePositions (function : JsonFunction) (count : Nat) : List Nat :=
  match function with
  | .quote | .array | .jsonbArray => List.range count
  | .object | .jsonbObject => (List.range count).filter (· % 2 == 1)
  | .set | .insert | .replace | .jsonbSet | .jsonbInsert | .jsonbReplace =>
    (List.range count).filter fun position => position ≥ 2 && position % 2 == 0
  | .extract | .arrowJson | .arrowValue | .typeName | .valid | .arrayLength | .json | .remove | .patch | .pretty
  | .errorPosition | .jsonb | .jsonbExtract | .jsonbRemove | .jsonbPatch => []

end Belay.Sqlite.Model.Resolved

/-! The SQL functions {lit}`json_type`, {lit}`json_array_length` and {lit}`json` (ADR 0012,
amendment 5, slice 6c; {lit}`jsonTypeFunc`, {lit}`jsonArrayLengthFunc` and
{lit}`jsonRemoveFunc` with one argument in 3.51.0). Each parses its JSON argument first,
then looks up the optional path as {lit}`json_extract` does; a NULL argument, a NULL path
and a path that selects nothing give NULL. -/

namespace Belay.Sqlite.Model.Json

open Belay.Sqlite.Model

/-- The JSON type name of a node ({lit}`jsonbType`): {lit}`integer` for a number without a
fraction or an exponent, also beyond 64 bits and in hexadecimal, and {lit}`real` for every
other number, {lit}`9e999` of an infinity included. -/
def JsonNode.typeName : JsonNode → String
  | .null => "null"
  | .true => "true"
  | .false => "false"
  | .int _ | .int5 _ => "integer"
  | .float _ | .float5 _ => "real"
  | .text _ | .textj _ | .text5 _ | .textraw _ => "text"
  | .array _ => "array"
  | .object _ => "object"

/-- The node that a JSON function reads: the parsed JSON argument, or the node at the
path when a path is given; {lit}`none` for NULL arguments and for a path that selects
nothing. -/
def selectNode (json : Value) (path : Option Value) : Except JsonError (Option JsonNode) :=
  match parseJsonArgument json with
  | .error error => .error error
  | .ok none => .ok none
  | .ok (some node) =>
    match path with
    | none => .ok (some node)
    | some path =>
      match valueText path with
      | none => .ok none
      | some pathBytes => lookupFullPath node pathBytes

/-- The value of a selected node, or NULL when nothing is selected. -/
def selectedValue (selected : Except JsonError (Option JsonNode)) (value : JsonNode → Value) :
    Except JsonError Value :=
  match selected with
  | .error error => .error error
  | .ok none => .ok .null
  | .ok (some node) => .ok (value node)

/-- {lit}`json_type(json [, path])`: the type name of the selected node as TEXT. -/
def jsonType (json : Value) (path : Option Value) : Except JsonError Value :=
  selectedValue (selectNode json path) fun node => .text node.typeName.toUTF8.toList

/-- {lit}`json_array_length(json [, path])`: the number of elements of the selected array,
and 0 for any other node. -/
def jsonArrayLength (json : Value) (path : Option Value) : Except JsonError Value :=
  selectedValue (selectNode json path) fun
    | .array items => .integer items.length
    | .null | .true | .false | .int _ | .int5 _ | .float _ | .float5 _ | .text _ | .textj _ | .text5 _
    | .textraw _ | .object _ => .integer 0

/-- {lit}`json(json)`: the rendered JSON text of the argument ({name}`renderNode`). -/
def jsonText (json : Value) : Except JsonError Value :=
  selectedValue (selectNode json none) fun node => .text (renderNode node)

/-! The JSONB results of the {lit}`jsonb_*` functions (ADR 0015, slice 4), from SQLite 3.51.0's
{lit}`jsonReturnParse` and {lit}`jsonReturnStringAsBlob`: a function that edits a tree gives its
JSONB ({lit}`encodeNode`), and a function that writes JSON text, such as {lit}`jsonb_array`,
converts the text, so a string is {lit}`TEXT` or {lit}`TEXTJ` and never {lit}`TEXTRAW`. -/

/-- The result of a function from its tree: JSON text ({name}`renderNode`), or JSONB
({name}`encodeNode`) for a {lit}`jsonb_*` function ({lit}`binary`). -/
def nodeOutput (binary : Bool) (node : JsonNode) : Value :=
  if binary then .blob (encodeNode node) else .text (renderNode node)

/-- A result of JSON text as JSONB ({lit}`jsonReturnStringAsBlob`): TEXT becomes the JSONB of
its tree; another value, such as NULL, stays. -/
def textAsJsonb : Value → Value
  | .text bytes => match parseJsonText bytes with
    | some node => .blob (encodeNode node)
    | none => .text bytes
  | value@(.null) | value@(.integer _) | value@(.real _) | value@(.blob _) => value

/-- {lit}`jsonb(json)` ({lit}`jsonbFunc`): the JSONB of the argument's tree, NULL for NULL. A JSONB
argument that the model reads is its own encoding, so it comes back unchanged. -/
def jsonbValue (json : Value) : Except JsonError Value :=
  selectedValue (selectNode json none) (nodeOutput Bool.true)

/-- {lit}`jsonb_extract(json, path, ...)` ({lit}`jsonExtractFunc` with {lit}`JSON_BLOB`): with one
path, the JSONB of a selected array or object and the SQL value of another node, as
{name}`extract` gives it; with no path NULL; with several paths the JSON array text of
{name}`extract` as JSONB. -/
def jsonbExtract (json : Value) (paths : List Value) : Except JsonError Value :=
  match paths with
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
        | .ok (some found@(.array _)) | .ok (some found@(.object _)) => .ok (.blob (encodeNode found))
        | .ok (some found@.null) | .ok (some found@.true) | .ok (some found@.false) | .ok (some found@(.int _))
        | .ok (some found@(.int5 _)) | .ok (some found@(.float _)) | .ok (some found@(.float5 _))
        | .ok (some found@(.text _)) | .ok (some found@(.textj _)) | .ok (some found@(.text5 _))
        | .ok (some found@(.textraw _)) => sqlValueOfNode found
  | [] | _ :: _ :: _ => (extract json paths).map textAsJsonb

/-! The table-valued function {lit}`json_each(json [, path])` on TEXT, INTEGER, REAL and
NULL arguments ({lit}`jsonEachFilter`, {lit}`jsonEachColumn` and {lit}`jsonEachNext` in
3.51.0, without the recursion of {lit}`json_tree`). It gives one row per element of the
selected array, one row per member of the selected object, or one row for a selected
scalar. -/

/-- The cells that are the same in every row of one call: the root path text, which is
the {lit}`path` column and the hidden {lit}`root` column, and the cell of the hidden
{lit}`json` column. -/
structure EachContext where
  /-- The root path as given, up to its first NUL byte, or {lit}`$` without one. -/
  rootPath : List UInt8
  /-- The JSON argument: a JSONB BLOB as it is, else TEXT as {lit}`sqlite3_value_text` gives it,
  up to its first NUL byte ({lit}`JEACH_JSON`). -/
  json : Value

/-- Whether a node is an array or an object; {lit}`jsonEachColumn` gives no {lit}`atom`
for these. -/
def JsonNode.isContainer : JsonNode → Bool
  | .array _ | .object _ => Bool.true
  | .null | .true | .false | .int _ | .int5 _ | .float _ | .float5 _ | .text _ | .textj _ | .text5 _
  | .textraw _ => Bool.false

/-- The path step of an object member that {lit}`jsonAppendPathName` prints: {lit}`.label`
when the stored label starts with an ASCII letter and has only ASCII letters and digits,
else {lit}`."label"` with the stored bytes as they are, escapes included. -/
def memberPathStep (label : List UInt8) : List UInt8 :=
  let plain := match label with
    | first :: _ => isAsciiAlpha first && label.all isAsciiAlnum
    | [] => Bool.false
  if plain then 46 :: label else [46, 34] ++ label ++ [34]

/-- The path step {lit}`[N]` of array element N, as {lit}`jsonAppendPathName` prints it. -/
def itemPathStep (index : Nat) : List UInt8 := [91] ++ (toString index).toUTF8.toList ++ [93]

/-- One row of {lit}`json_each` in column order {lit}`key`, {lit}`value`, {lit}`type`,
{lit}`atom`, {lit}`id`, {lit}`parent`, {lit}`fullkey`, {lit}`path`, {lit}`json`,
{lit}`root`. The {lit}`value` is the SQL value of the node as {lit}`json_extract` gives
it; {lit}`parent` is always NULL because {lit}`json_each` does not recurse. -/
def eachRow (context : EachContext) (key : Value) (node : JsonNode) (id : Nat) (fullKey : List UInt8) :
    Except JsonError (List Value) := do
  let value ← sqlValueOfNode node
  let atom := if node.isContainer then Value.null else value
  pure [key, value, .text node.typeName.toUTF8.toList, atom, .integer id, .null, .text fullKey,
    .text context.rootPath, context.json, .text context.rootPath]

/-- The rows of the elements of an array from element {lit}`index`, whose JSONB starts at
{lit}`offset`: the key is the index and the id is the element's offset. -/
def itemRows (context : EachContext) : List JsonNode → Nat → Nat → Except JsonError (List (List Value))
  | [], _, _ => pure []
  | item :: rest, index, offset => do
    let row ← eachRow context (.integer index) item offset (context.rootPath ++ itemPathStep index)
    let others ← itemRows context rest (index + 1) (offset + jsonbSize item)
    pure (row :: others)

/-- The rows of the members of an object, whose JSONB starts at {lit}`offset`: the key is
the decoded label and the id is the offset of the label. A label that is not a string is
malformed JSONB; a parsed text never has one. -/
def memberRows (context : EachContext) : List (JsonNode × JsonNode) → Nat → Except JsonError (List (List Value))
  | [], _ => pure []
  | (label, value) :: rest, offset => do
    let some (text, _) := label.labelText | throw JsonError.malformed
    let key ← sqlValueOfNode label
    let row ← eachRow context key value offset (context.rootPath ++ memberPathStep text)
    let others ← memberRows context rest (offset + jsonbSize label + jsonbSize value)
    pure (row :: others)

/-- The rows for the node that the root path selects. A container gives a row per child.
A scalar gives one row with a NULL key, the root path as {lit}`fullkey`, and as id the
offset of its label when the path ends at an object member, else its own offset
({lit}`jsonEachFilter` sets {lit}`p->i` to {lit}`iLabel`). -/
def selectedRows (context : EachContext) (located : LocatedNode) : Except JsonError (List (List Value)) :=
  let start := jsonbChildrenStart located.node located.offset
  match located.node with
  | .array items => itemRows context items 0 start
  | .object members => memberRows context members start
  | .null | .true | .false | .int _ | .int5 _ | .float _ | .float5 _ | .text _ | .textj _ | .text5 _
  | .textraw _ =>
    (eachRow context .null located.node (located.labelOffset.getD located.offset) context.rootPath).map
      fun row => [row]

/-- The node at the root path of {lit}`json_each`, as {lit}`jsonEachFilter` finds it: the
path text up to its first NUL byte must start with {lit}`$`, else it is a bad path; a
path that selects nothing gives {lit}`none`. Malformed JSONB, which a parsed text never
has, is also a bad path. -/
def eachRoot (root : JsonNode) (path : List UInt8) : Except JsonError (Option LocatedNode) :=
  if path.head? == some 36 then
    match lookupPath path 1 root with
    | .found located => .ok (some located)
    | .notFound => .ok none
    | .pathError | .malformed => .error (.badPath path)
  else .error (.badPath path)

/-- The rows of the table-valued function {lit}`json_each(json [, path])`: one list of ten cells
per row, in the column order key, value, type, atom, id, parent, fullkey, path, json, root.
The JSON argument is parsed first, so malformed JSON is an error even with a NULL path. A
NULL argument, a NULL path and a path that selects nothing give no rows. -/
def eachRows (json : Value) (path : Option Value) : Except JsonError (List (List Value)) :=
  match parseJsonArgument json with
  | .error error => .error error
  | .ok none => .ok []
  | .ok (some root) =>
    let jsonCell := match json with
      | .blob bytes => if isJsonb bytes then json else .text (cString bytes)
      | .null | .integer _ | .real _ | .text _ => .text (cString ((valueText json).getD []))
    match path with
    | none => selectedRows ⟨[36], jsonCell⟩ ⟨root, 0, none⟩
    | some pathValue =>
      match valueText pathValue with
      | none => .ok []
      | some pathBytes =>
        let rootPath := cString pathBytes
        match eachRoot root rootPath with
        | .error error => .error error
        | .ok none => .ok []
        | .ok (some located) => selectedRows ⟨rootPath, jsonCell⟩ located

end Belay.Sqlite.Model.Json
