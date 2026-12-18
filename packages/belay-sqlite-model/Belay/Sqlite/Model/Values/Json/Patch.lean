module

public import Belay.Sqlite.Model.Values.Core.Functions
public import Belay.Sqlite.Model.Values.Core.Names
public import Belay.Sqlite.Model.Values.Json.Bytes
public import Belay.Sqlite.Model.Values.Json.Representation
import Belay.Sqlite.Model.Values.Json.Build
import Belay.Sqlite.Model.Values.Json.Functions
import Belay.Sqlite.Model.Values.Json.Paths

public section

set_option doc.verso true

/-! The JSON functions {lit}`json_patch`, {lit}`json_pretty` and {lit}`json_error_position`
(ADR 0015, slice 3), from SQLite 3.51.0's JSON code, over the node tree of their JSON
arguments. -/

namespace Belay.Sqlite.Model.Json

open Belay.Sqlite.Model

mutual
/-- SQLite's RFC 7396 merge patch of a target ({lit}`jsonMergePatch`): a patch that is no object
replaces the target; else the target becomes an object (an empty one when it is not), and
each member of the patch in order removes the first target member with the same label when
its value is {lit}`null`, merges into it when it exists, and else is added at the end, merged
into {lit}`null` when it is an object. The fuel bounds the calls: each node of the patch uses
at most two, and its text has a byte for each node. -/
def mergePatch : Nat → JsonNode → JsonNode → JsonNode
  | 0, target, _ => target
  | fuel + 1, target, patch => match patch with
    | .object patchMembers =>
      let members := match target with
        | .object members => members
        | .null | .true | .false | .int _ | .int5 _ | .float _ | .float5 _ | .text _ | .textj _ | .text5 _
        | .textraw _ | .array _ => []
      .object (mergeMembers fuel members patchMembers)
    | .null | .true | .false | .int _ | .int5 _ | .float _ | .float5 _ | .text _ | .textj _ | .text5 _
    | .textraw _ | .array _ => patch

/-- The members of a target object after each member of a patch in order ({name}`mergePatch`). -/
def mergeMembers : Nat → List (JsonNode × JsonNode) → List (JsonNode × JsonNode) → List (JsonNode × JsonNode)
  | 0, members, _ => members
  | _, members, [] => members
  | fuel + 1, members, (label, value) :: rest =>
    let same := fun (other : JsonNode × JsonNode) => match label.labelText, other.1.labelText with
      | some (text, raw), some (otherText, otherRaw) => labelsMatch text raw otherText otherRaw
      | some _, none | none, _ => false
    let members := match members.findIdx? same, value with
      | some index, .null => members.eraseIdx index
      | some index, .true | some index, .false | some index, .int _ | some index, .int5 _
      | some index, .float _ | some index, .float5 _ | some index, .text _ | some index, .textj _
      | some index, .text5 _ | some index, .textraw _ | some index, .array _ | some index, .object _ =>
        members.set index ((members.getD index (.null, .null)).1,
          mergePatch fuel (members.getD index (.null, .null)).2 value)
      | none, .null => members
      | none, .object _ => members ++ [(label, mergePatch fuel .null value)]
      | none, .true | none, .false | none, .int _ | none, .int5 _ | none, .float _ | none, .float5 _
      | none, .text _ | none, .textj _ | none, .text5 _ | none, .textraw _ | none, .array _ =>
        members ++ [(label, value)]
    mergeMembers fuel members rest
end

/-- {lit}`json_patch(target, patch)` ({lit}`jsonPatchFunc`): NULL for a NULL argument, else the result
of {name}`mergePatch` as text, or as JSONB for {lit}`binary` ({name}`nodeOutput`). -/
def jsonPatch (binary : Bool) (target patch : Value) : Except JsonError Value := do
  let target ← parseJsonArgument target
  let patch ← parseJsonArgument patch
  match target, patch with
  | some target, some patch =>
    .ok (nodeOutput binary (mergePatch (2 * (renderNode patch).length + 2) target patch))
  | none, _ | some _, none => .ok .null

mutual
/-- The pretty text of a node ({lit}`jsonTranslateBlobToPrettyText`) at a nesting level: an array or
an object with each element or member on its own line, indented once per level, members as
{lit}`label: value`; an empty one as {lit}`[]` or {lit}`{}`; other nodes as {name}`renderNode`. -/
def prettyNode (indent : List UInt8) (level : Nat) : JsonNode → List UInt8
  | .array [] => [91, 93]
  | .array items => [91, 10] ++ prettyItems indent (level + 1) items ++ [10] ++ List.flatten (List.replicate level indent) ++ [93]
  | .object [] => [123, 125]
  | .object members =>
    [123, 10] ++ prettyMembers indent (level + 1) members ++ [10] ++ List.flatten (List.replicate level indent) ++ [125]
  | node@(.null) | node@(.true) | node@(.false) | node@(.int _) | node@(.int5 _) | node@(.float _)
  | node@(.float5 _) | node@(.text _) | node@(.textj _) | node@(.text5 _) | node@(.textraw _) => renderNode node

/-- The elements of an array, each indented, separated by {lit}`,` and a new line. -/
def prettyItems (indent : List UInt8) (level : Nat) : List JsonNode → List UInt8
  | [] => []
  | [item] => List.flatten (List.replicate level indent) ++ prettyNode indent level item
  | item :: rest => List.flatten (List.replicate level indent) ++ prettyNode indent level item ++ [44, 10] ++
      prettyItems indent level rest

/-- The members of an object, each indented as {lit}`label: value`, separated by {lit}`,` and a new
line. -/
def prettyMembers (indent : List UInt8) (level : Nat) : List (JsonNode × JsonNode) → List UInt8
  | [] => []
  | [(label, value)] => List.flatten (List.replicate level indent) ++ renderNode label ++ [58, 32] ++
      prettyNode indent level value
  | (label, value) :: rest => List.flatten (List.replicate level indent) ++ renderNode label ++ [58, 32] ++
      prettyNode indent level value ++ [44, 10] ++ prettyMembers indent level rest
end

/-- {lit}`json_pretty(json [, indent])` ({lit}`jsonPrettyFunc`): NULL for NULL JSON; the indent is
four spaces without an argument or for NULL, else the C string of the argument. -/
def jsonPretty (json : Value) (indent : Option Value) : Except JsonError Value :=
  match parseJsonArgument json with
  | .error error => .error error
  | .ok none => .ok .null
  | .ok (some node) =>
    let indent := match indent.bind valueText with
      | some bytes => bytes.takeWhile (· != 0)
      | none => [32, 32, 32, 32]
    .ok (.text (prettyNode indent 0 node))

/-- {lit}`json_error_position(json)` ({lit}`jsonErrorFunc`): NULL for NULL, 0 for well-formed JSON
text; the position of an error in malformed text is not described ({lit}`unmodeledPosition`). -/
def jsonErrorPosition (json : Value) : Except JsonError Value :=
  match parseJsonArgument json with
  | .ok none => .ok .null
  | .ok (some _) => .ok (.integer 0)
  | .error .malformed => .error .unmodeledPosition
  | .error error => .error error

/-! The JSON functions of a resolved expression (ADR 0012, amendment 5, slices 6b and 6c;
ADR 0015, slice 3): each {lit}`Resolved.JsonFunction` applied to the values of its arguments
and whether each has SQLite's JSON subtype. -/

/-- The value of a JSON function over its arguments, or its error. Each argument is a value
and whether it has SQLite's JSON subtype, which only {lit}`json_quote`, {lit}`json_array`,
{lit}`json_object` and the values of the edit functions read.
{lit}`json_extract` takes the JSON and its paths ({name}`extract`); {lit}`->` and
{lit}`->>` take the JSON and one path ({name}`arrowJson`, {name}`arrowValue`);
{lit}`json_type` and {lit}`json_array_length` the JSON and an optional path
({name}`jsonType`, {name}`jsonArrayLength`); {lit}`json_valid` the JSON and optional
flags, 1 without them ({name}`jsonValid`); {lit}`json` the JSON ({name}`jsonText`);
{lit}`json_quote` one value ({name}`sqlValueText`); {lit}`json_array` and {lit}`json_object` any
values ({name}`jsonArray`, {name}`jsonObject`); the edit functions the JSON, then paths and
values ({name}`jsonEdit`, {name}`jsonRemove`); {lit}`json_patch` two JSON values
({name}`jsonPatch`); {lit}`json_pretty` the JSON and an optional indent ({name}`jsonPretty`); and
{lit}`json_error_position` the JSON ({name}`jsonErrorPosition`). Each {lit}`jsonb_*` function
takes the arguments of its {lit}`json_*` form and gives JSONB: {lit}`jsonb` ({name}`jsonbValue`),
{lit}`jsonb_extract` ({name}`jsonbExtract`), the tree of an edit ({name}`nodeOutput`), and the
text of {lit}`json_array` and {lit}`json_object` converted ({name}`textAsJsonb`).
Resolution gives each function a number of arguments that SQLite accepts; any other count
is NULL. For example,
{lean}`apply .arrowValue [(.text "[7]".toUTF8.toList, false), (.integer 0, false)]` is
{lit}`.ok (.integer 7)`. -/
def apply (function : Resolved.JsonFunction) (arguments : List (Value × Bool)) : Except JsonError Value :=
  match function, arguments.map (·.1) with
  | .extract, [] => .ok .null
  | .extract, json :: paths => extract json paths
  | .arrowJson, [json, path] => arrowJson json path
  | .arrowValue, [json, path] => arrowValue json path
  | .typeName, [json] => jsonType json none
  | .typeName, [json, path] => jsonType json (some path)
  | .valid, [json] => jsonValid json (.integer 1)
  | .valid, [json, flags] => jsonValid json flags
  | .arrayLength, [json] => jsonArrayLength json none
  | .arrayLength, [json, path] => jsonArrayLength json (some path)
  | .json, [json] => jsonText json
  | .quote, [value] => (sqlValueText value (arguments.headD (.null, false)).2).map Value.text
  | .array, _ => jsonArray arguments
  | .object, _ => jsonObject arguments
  | .set, _ => jsonEdit Bool.false .set arguments
  | .insert, _ => jsonEdit Bool.false .insert arguments
  | .replace, _ => jsonEdit Bool.false .replace arguments
  | .remove, values => jsonRemove Bool.false values
  | .patch, [target, patch] => jsonPatch Bool.false target patch
  | .jsonb, [json] => jsonbValue json
  | .jsonbExtract, [] => .ok .null
  | .jsonbExtract, json :: paths => jsonbExtract json paths
  | .jsonbArray, _ => (jsonArray arguments).map textAsJsonb
  | .jsonbObject, _ => (jsonObject arguments).map textAsJsonb
  | .jsonbSet, _ => jsonEdit Bool.true .set arguments
  | .jsonbInsert, _ => jsonEdit Bool.true .insert arguments
  | .jsonbReplace, _ => jsonEdit Bool.true .replace arguments
  | .jsonbRemove, values => jsonRemove Bool.true values
  | .jsonbPatch, [target, patch] => jsonPatch Bool.true target patch
  | .pretty, [json] => jsonPretty json none
  | .pretty, [json, indent] => jsonPretty json (some indent)
  | .errorPosition, [json] => jsonErrorPosition json
  | .arrowJson, _ | .arrowValue, _ | .typeName, _ | .valid, _ | .arrayLength, _ | .json, _ | .quote, _
  | .patch, _ | .pretty, _ | .errorPosition, _ | .jsonb, _ | .jsonbPatch, _ => .ok .null

end Belay.Sqlite.Model.Json
