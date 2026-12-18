module

public import Belay.Sqlite.Model.Values.Json.Build
public import Belay.Sqlite.Model.Values.Json.Bytes
public import Belay.Sqlite.Model.Values.Json.Edit
public import Belay.Sqlite.Model.Values.Json.Functions
public import Belay.Sqlite.Model.Values.Json.Patch
public import Belay.Sqlite.Model.Values.Json.Paths
public import Belay.Sqlite.Model.Values.Json.Representation
import all Belay.Sqlite.Model.Values.Json.Build
import all Belay.Sqlite.Model.Values.Json.Bytes
import all Belay.Sqlite.Model.Values.Json.Edit
import all Belay.Sqlite.Model.Values.Json.Functions
import all Belay.Sqlite.Model.Values.Json.Jsonb
import all Belay.Sqlite.Model.Values.Json.Patch
import all Belay.Sqlite.Model.Values.Json.Paths
import all Belay.Sqlite.Model.Values.Json.Read
import all Belay.Sqlite.Model.Values.Json.Representation

public section

set_option doc.verso true

/-! Laws for JSON group members. -/

namespace Belay.Sqlite.Model.Json

open Belay.Sqlite.Model

/-- For each list of rows: {name}`groupMembers` gives the same result over the rows whose label
is not NULL ({name}`valueText` gives a text) as over all rows. This is the same member list when
it succeeds, and the same error when a kept row fails, because a row with a NULL label adds no
member and no error. Proof sketch: induction on the rows; a NULL label is skipped on both sides. -/
theorem groupMembers_filter : ∀ rows : List (Value × Value × Bool),
    groupMembers (rows.filter fun row => (valueText row.1).isSome) = groupMembers rows
  | [] => rfl
  | (label, value, json) :: rest => by
    cases text : valueText label <;>
      simp [groupMembers, text, groupMembers_filter rest]

/-- For every list of JSON object entries, omitting rows with NULL labels gives the
same object. Proof sketch: {name}`groupMembers_filter` preserves both members and errors. -/
theorem groupObject_filter (rows : List (Value × Value × Bool)) :
    groupObject (rows.filter fun row => (valueText row.1).isSome) = groupObject rows := by
  rw [groupObject, groupObject, groupMembers_filter]

end Belay.Sqlite.Model.Json

/-! Safety of JSON paths and of the data operations shared by text and binary functions. -/

namespace Belay.Sqlite.Model.Resolved.CallSafety
open Json

/-- The JSON operation returns a result of its own type, which may include a missing path. -/
def Returns (result : Except JsonError α) : Prop := ∃ out, result = .ok out

/-- The input parses and the operation succeeds on its root if there is one.
A SQL NULL input has no root. -/
def RootReady (v : Value) (next : JsonNode → Prop) : Prop :=
  Returns (parseJsonArgument v) ∧ ∀ root, parseJsonArgument v = .ok (some root) → next root

/-- The edit has its initial document and complete path/value pairs. Its document parses
and applying the edits to a present root succeeds. The zero-argument evaluator returns NULL. -/
def EditInputs (mode : EditMode) : List (Value × Bool) → Prop
  | [] => True
  | (v, _) :: rest => (rest.length + 1) % 2 ≠ 0 ∧ RootReady v (fun root => Returns (applyEdits mode root rest))

/-- The document parses and each removal on its root succeeds. With no arguments the model returns NULL. -/
def RemoveInputs : List Value → Prop
  | [] => True
  | v :: paths => RootReady v (fun root => Returns (applyRemovals root paths))

/-- Mapping a successful result returns the mapped value. Substitute its witness. -/
theorem map_ok (fn : α → β) {result : Except JsonError α} (h : Returns result) :
    Returns (result.map fn) := by obtain ⟨v, eq⟩ := h; exact ⟨fn v, eq ▸ rfl⟩

/-- For a single path the document must parse, lookup must succeed when the path has text,
and a found node must convert to an SQL value. Several paths use the array extractor on the
parsed root. NULLs and missing paths are successful SQL results. -/
def ExtractInputs (v : Value) : List Value → Prop
  | [] => True
  | [p] => RootReady v fun n => ∀ bytes, valueText p = some bytes →
      Returns (lookupFullPath n bytes) ∧
      ∀ found, lookupFullPath n bytes = .ok (some found) → Returns (sqlValueOfNode found)
  | p :: q :: ps => RootReady v fun n => Returns (extractSeveral n (p :: q :: ps) [])

/-- The input conditions hold exactly when text extraction returns a value. Reduce both
sides along the parse, path conversion and lookup results. -/
theorem extractInputs_iff (v : Value) (paths : List Value) :
    ExtractInputs v paths ↔ Returns (extract v paths) := by
  rcases paths with _ | ⟨p, _ | ⟨q, ps⟩⟩
  · simp [ExtractInputs, Returns, extract]
  · unfold ExtractInputs RootReady extract Returns
    cases eq : parseJsonArgument v with
    | error => simp
    | ok n =>
      cases n with
      | none => simp
      | some root =>
        cases h : valueText p with
        | none => simp [h]
        | some bytes =>
          cases found : lookupFullPath root bytes with
          | error => simp [h, found]
          | ok result => cases result <;> simp [h, found]
  · unfold ExtractInputs RootReady extract Returns
    cases eq : parseJsonArgument v with
    | error => simp
    | ok n => cases n <;> simp

/-- If text extraction returns any SQL value, the document and paths satisfy
{name}`ExtractInputs`. Use the reverse direction of {name}`extractInputs_iff` so a proof
search can apply this implication directly. -/
theorem pathsOfExtraction {v paths} (ok : Returns (Json.extract v paths)) : ExtractInputs v paths :=
  (extractInputs_iff v paths).mpr ok

/-- Binary extraction returns a value on the same safe inputs as text extraction.
For one path only the rendering of a found container differs. For several paths the
binary function maps the text result to JSONB. -/
theorem binaryExtract_ok {v paths} (h : ExtractInputs v paths) : Returns (jsonbExtract v paths) := by
  rcases paths with _ | ⟨p, _ | ⟨q, ps⟩⟩
  · exact ⟨_, rfl⟩
  · obtain ⟨⟨n, eq⟩, path⟩ := h
    unfold jsonbExtract
    rw [eq]
    cases n with
    | none => exact ⟨_, rfl⟩
    | some root =>
      cases hp : valueText p with
      | none => simp [Returns, hp]
      | some bytes =>
        obtain ⟨⟨node, found⟩, ok⟩ := path root eq bytes hp
        simp only [hp, found]
        cases node with
        | none => exact ⟨_, rfl⟩
        | some n => cases n <;> first | exact ⟨_, rfl⟩ | exact ok _ found
  · exact map_ok _ ((extractInputs_iff _ _).mp h)

/-! Input conditions for the JSON and JSONB scalar functions, with SQLite subtype flags. -/

open Json

/-- Input conditions for {name}`Json.apply`, on values paired with their JSON subtype flags:
* JSON and JSONB extraction require {name}`ExtractInputs` on the document and path list.
* Both arrows require a successful lookup. The SQL-value arrow also requires conversion
  of each found node to an SQL value.
* Type and array length require successful selection with their optional path. JSON and
  JSONB conversion require selection of the document root.
* One-argument validation accepts every value. With two arguments the flags must be accepted.
* Quote requires conversion to JSON text with the original subtype flag. Array constructors
  require all elements to convert. Object constructors require an even argument count and
  successful construction of the members. Both encodings use the same checks.
* Set, insert and replace require {name}`EditInputs` for the corresponding mode. Remove
  requires {name}`RemoveInputs`. Patch requires both input documents to parse.
* Pretty with either arity and error position require the document to parse.
* Extraction with no arguments and the remaining default arities require no evidence.
  These arity defaults describe the evaluator after the separate resolution check. -/
def JsonInputs (f : JsonFunction) (args : List (Value × Bool)) : Prop :=
  match f, args.map (·.1) with
  | .extract, v :: paths | .jsonbExtract, v :: paths => ExtractInputs v paths
  | .arrowJson, [v, p] => Returns (arrowSelect v p)
  | .arrowValue, [v, p] => Returns (arrowSelect v p) ∧
      ∀ n, arrowSelect v p = .ok (some n) → Returns (sqlValueOfNode n)
  | .typeName, [v] | .arrayLength, [v] | .json, [v] | .jsonb, [v] => Returns (selectNode v none)
  | .typeName, [v, p] | .arrayLength, [v, p] => Returns (selectNode v (some p))
  | .valid, [_] => True
  | .valid, [_, flags] => flagsAccepted (flagsValue flags) = true
  | .quote, [v] => Returns (sqlValueText v (args.headD (.null, false)).2)
  | .array, _ | .jsonbArray, _ => Returns (sqlValueTexts args)
  | .object, _ | .jsonbObject, _ => args.length % 2 ≠ 1 ∧ Returns (objectMembers args)
  | .set, _ | .jsonbSet, _ => EditInputs .set args
  | .insert, _ | .jsonbInsert, _ => EditInputs .insert args
  | .replace, _ | .jsonbReplace, _ => EditInputs .replace args
  | .remove, vs | .jsonbRemove, vs => RemoveInputs vs
  | .patch, [v, w] | .jsonbPatch, [v, w] => Returns (parseJsonArgument v) ∧ Returns (parseJsonArgument w)
  | .pretty, [v] | .pretty, [v, _] | .errorPosition, [v] => Returns (parseJsonArgument v)
  | .extract, [] | .jsonbExtract, [] | .arrowJson, _ | .arrowValue, _ | .typeName, _ | .valid, _
  | .arrayLength, _ | .json, _ | .quote, _ | .patch, _ | .jsonbPatch, _ | .jsonb, _
  | .pretty, _ | .errorPosition, _ => True

/-- A successful document selection yields NULL or a rendered value. Substitute the selection. -/
private theorem selected_ok {s} (fn : JsonNode → Value) (h : Returns s) : Returns (selectedValue s fn) := by
  obtain ⟨v, eq⟩ := h
  cases v <;> simp [Returns, selectedValue, eq]

/-- Accepted flags give a validation result for every storage class. Reduce the flag check
and inspect the value, including the separate JSONB detection branch. -/
private theorem valid_ok (v flags : Value) (ok : flagsAccepted (flagsValue flags) = true) :
    Returns (jsonValid v flags) := by
  cases v <;> simp [Returns, jsonValid, ok] <;> split <;> exact ⟨_, rfl⟩

/-- Successful edits, with an odd argument count, can return text or JSONB.
Substitute the parse result and map the edited root into the chosen encoding. -/
private theorem edit_ok (b : Bool) (mode : EditMode) (args) (h : EditInputs mode args) :
    Returns (jsonEdit b mode args) := by
  cases args with
  | nil => exact ⟨_, rfl⟩
  | cons a rest =>
    obtain ⟨count, ⟨root, eq⟩, edits⟩ := h
    cases root with
    | none => simp [Returns, jsonEdit, count, eq]
    | some n => simpa [jsonEdit, count, eq] using map_ok (nodeOutput b) (edits n eq)

/-- If removal inputs are ready, JSON removal returns text or JSONB. Substitute the
parsed document and map the remaining optional root to its result. -/
private theorem remove_ok (b : Bool) (vs) (h : RemoveInputs vs) : Returns (jsonRemove b vs) := by
  cases vs with
  | nil => exact ⟨_, rfl⟩
  | cons v paths =>
    obtain ⟨⟨root, eq⟩, remove⟩ := h
    cases root with
    | none => simp [Returns, jsonRemove, eq]
    | some n =>
      obtain ⟨out, good⟩ := remove n eq
      simp [Returns, jsonRemove, eq, good, Except.map]

/-- Even length and successful construction of the members give a JSON object.
Rewrite the length check and map the members to the object text. -/
private theorem object_ok (args) (h : args.length % 2 ≠ 1 ∧ Returns (objectMembers args)) :
    Returns (jsonObject args) := by
  unfold jsonObject
  simp [h.1]
  exact map_ok _ h.2

/-- Two successfully parsed documents give a patch result, including NULL.
Substitute both results in the two parse steps. -/
private theorem patch_ok (b : Bool) (v w : Value)
    (h : Returns (parseJsonArgument v) ∧ Returns (parseJsonArgument w)) :
    Returns (jsonPatch b v w) := by
  obtain ⟨⟨n, eq⟩, ⟨m, eq'⟩⟩ := h
  cases n <;> cases m <;> simp [Returns, jsonPatch, eq, eq', Bind.bind, Except.bind]

/-- A parsed document has a pretty-printed result for any indent. Substitute its root. -/
private theorem pretty_ok (v indent) (ok : Returns (parseJsonArgument v)) : Returns (jsonPretty v indent) := by
  obtain ⟨n, eq⟩ := ok
  cases n <;> simp [Returns, jsonPretty, eq]

/-- A successfully parsed document has an error-position result. Substitute the parse result. -/
private theorem position_ok (v) (ok : Returns (parseJsonArgument v)) : Returns (jsonErrorPosition v) := by
  obtain ⟨n, eq⟩ := ok
  cases n <;> simp [Returns, jsonErrorPosition, eq]

/-- A successful arrow lookup returns JSON text or SQL NULL. Substitute the optional node. -/
private theorem arrow_ok (v p) (ok : Returns (arrowSelect v p)) : Returns (arrowJson v p) := by
  obtain ⟨n, eq⟩ := ok
  cases n <;> simp [Returns, arrowJson, eq]

/-- When the inputs satisfy {name}`JsonInputs`, the JSON function returns an SQL value.
Split on the function and its arity. Reuse the same parse, construction and edit proofs
for the corresponding text and binary outputs. -/
theorem json_returns {f : JsonFunction} {args : List (Value × Bool)} (safe : JsonInputs f args) :
    ∃ out, Json.apply f args = .ok out := by
  change Returns (Json.apply f args)
  cases f <;> rcases args with _ | ⟨a, _ | ⟨b, _ | ⟨c, tail⟩⟩⟩ <;>
    simp only [Json.apply, JsonInputs, List.map_cons, List.map_nil] at *
  all_goals first
    | exact ⟨_, rfl⟩
    | exact safe
    | exact map_ok _ safe
    | exact selected_ok _ safe
    | exact valid_ok _ _ (by decide)
    | exact valid_ok _ _ safe
    | exact edit_ok _ _ _ safe
    | exact remove_ok _ _ safe
    | exact (extractInputs_iff _ _).mp safe
    | exact binaryExtract_ok safe
    | exact object_ok _ safe
    | exact map_ok _ (object_ok _ safe)
    | exact map_ok _ (map_ok _ safe)
    | exact patch_ok _ _ _ safe
    | obtain ⟨⟨n, eq⟩, get⟩ := safe
      cases n with
      | none => exact ⟨.null, by simp [arrowValue, eq]⟩
      | some n => simpa [arrowValue, eq] using get n eq
    | exact pretty_ok _ _ safe
    | exact position_ok _ safe
    | exact arrow_ok _ _ safe

end Belay.Sqlite.Model.Resolved.CallSafety
