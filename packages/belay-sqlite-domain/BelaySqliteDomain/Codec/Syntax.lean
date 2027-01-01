module

public import BelaySqliteDomain.Forms.Syntax
public import Lean.Data.Json.FromToJson.Basic
import Lean.DocString.Syntax
meta import Lean.Parser.Term

public section

set_option doc.verso true

/-! The text frontend exchanges written statements as JSON. It can read and write a
{name}`Belay.Sqlite.Model.Syntax.Statement` before any name has been resolved. -/

namespace Belay.Sqlite.Model

/-- Byte transport rejects overflow instead of wrapping corrupt TEXT/BLOB data. -/
instance : Lean.FromJson UInt8 where
  fromJson? json := do
    let value ← json.getNat?
    if value < 256 then return UInt8.ofNat value else throw "byte outside 0..255"

/-- Encode bytes as JSON integers. REAL payloads use UInt64 decimal strings. -/
instance : Lean.ToJson UInt8 where
  toJson value := Lean.toJson value.toNat

/-- A name is a JSON string, as the frontend writes it; its bytes are the string's UTF-8
bytes. -/
instance : Lean.FromJson Identifier where
  fromJson? json := Identifier.ofString <$> json.getStr?

/-- A name as a JSON string: its text ({name}`Identifier.text`). -/
instance : Lean.ToJson Identifier where
  toJson name := Lean.Json.str name.text

/-! JSON transport of statement syntax: the derived instances of its types, the table options
with {lit}`strict` only for a {lit}`STRICT` table, and statements with each default field
({lit}`alias`, {lit}`subqueries`, {lit}`having`, {lit}`distinct`, {lit}`compound`) only when it differs from its default, so that the records of earlier statements keep their form. -/

deriving instance Lean.FromJson, Lean.ToJson for Comparison, ArithmeticOperator
deriving instance Lean.FromJson, Lean.ToJson for ConflictAlgorithm
deriving instance Lean.FromJson, Lean.ToJson for Syntax.QuoteKind, Syntax.NameToken
deriving instance Lean.FromJson, Lean.ToJson for Syntax.ForeignKeyAction
deriving instance Lean.FromJson, Lean.ToJson for Syntax.RaiseKind
/-- A source text as JSON: the plain string when no name token is recorded, so that the records
of texts without tokens keep the form that they had before the tokens existed, else an object
with the text and its tokens. -/
instance : Lean.ToJson Syntax.SourceText where
  toJson source := match source.tokens with
    | [] => Lean.toJson source.text
    | tokens => Lean.Json.mkObj [("text", Lean.toJson source.text), ("tokens", Lean.toJson tokens)]

/-- Read a source text ({name}`Syntax.SourceText`) from a string or from an object. -/
instance : Lean.FromJson Syntax.SourceText where
  fromJson? json := match json with
    | .str text => .ok { text }
    | _ => do return { text := ← json.getObjValAs? String "text", tokens := ← json.getObjValAs? _ "tokens" }

/-- Supply missing constructor fields before calling the derived reader.
An explicit field still goes through its type check. -/
def Syntax.withDefaultFieldsJson (defaults : List (String × String × Lean.Json)) (json : Lean.Json) : Lean.Json :=
  defaults.foldl (fun json (key, field, default) => match json, json.getObjVal? key with
    | .obj outer, .ok (.obj fields) => match fields.get? field with
      | some _ => json
      | none => .obj (outer.insert key (.obj (fields.insert field default)))
    | _, _ => json) json

/-- Keep the existing wire format when a constructor gains an optional field. -/
def Syntax.withoutDefaultFieldsJson (defaults : List (String × String × Lean.Json)) (json : Lean.Json) : Lean.Json :=
  defaults.foldl (fun json (key, field, default) => match json, json.getObjVal? key with
    | .obj outer, .ok (.obj fields) =>
      if fields.get? field == some default then .obj (outer.insert key (.obj (fields.erase field))) else json
    | _, _ => json) json

/-- Both forms of PRIMARY KEY omit the flag for ordinary allocation. -/
def Syntax.keyDefaults : List (String × String × Lean.Json) := [("primaryKey", "autoIncrement", .bool false)]

deriving instance Lean.FromJson, Lean.ToJson for Syntax.Expr, Syntax.DefaultExpression, Syntax.ColumnConstraint
deriving instance Lean.FromJson, Lean.ToJson for Syntax.TableConstraint

/-- Preserve the JSON of an ordinary column key. -/
instance (priority := high) : Lean.ToJson Syntax.ColumnConstraint where
  toJson key := Syntax.withoutDefaultFieldsJson Syntax.keyDefaults (Lean.toJson key)

/-- Read a column key without the flag as an ordinary key. -/
instance (priority := high) : Lean.FromJson Syntax.ColumnConstraint where
  fromJson? json := Lean.fromJson? (Syntax.withDefaultFieldsJson Syntax.keyDefaults json)

/-- Preserve the JSON of an ordinary table key. -/
instance (priority := high) : Lean.ToJson Syntax.TableConstraint where
  toJson key := Syntax.withoutDefaultFieldsJson Syntax.keyDefaults (Lean.toJson key)

/-- Read a table key without the flag as an ordinary key. -/
instance (priority := high) : Lean.FromJson Syntax.TableConstraint where
  fromJson? json := Lean.fromJson? (Syntax.withDefaultFieldsJson Syntax.keyDefaults json)


deriving instance Lean.FromJson, Lean.ToJson for Syntax.ResultColumn, Syntax.OrderTerm
deriving instance Lean.FromJson, Lean.ToJson for Syntax.ColumnDefinition
deriving instance Lean.FromJson, Lean.ToJson for Syntax.TableReference, Syntax.Join
deriving instance Lean.FromJson, Lean.ToJson for CompoundOperator, Syntax.Compound, Syntax.CommonTable, Syntax.Subquery,
  Syntax.SelectBody
deriving instance Lean.FromJson, Lean.ToJson for Syntax.ConflictAction, Syntax.ConflictClause
deriving instance Lean.FromJson, Lean.ToJson for Syntax.TriggerTime, Syntax.TriggerEvent, Syntax.BodyStatement
deriving instance Lean.FromJson, Lean.ToJson for Syntax.PragmaSetting, Syntax.Pragma
/-- The table options as JSON, with {lit}`strict` only for a {lit}`STRICT` table, so the
records of other tables keep their form. -/
instance : Lean.ToJson Syntax.TableOptions where
  toJson options := Lean.Json.mkObj ([("withoutRowid", Lean.toJson options.withoutRowid)] ++
    (if options.strict then [("strict", Lean.toJson true)] else []))

/-- Read the table options ({name}`Syntax.TableOptions`); a missing {lit}`strict` is a table
that is not {lit}`STRICT`. -/
instance : Lean.FromJson Syntax.TableOptions where
  fromJson? json := do
    let strict : Bool := (json.getObjValAs? Bool "strict").toOption.getD false
    return { withoutRowid := ← json.getObjValAs? Bool "withoutRowid", strict }
deriving instance Lean.FromJson, Lean.ToJson for Syntax.BeginMode
deriving instance Lean.FromJson, Lean.ToJson for Syntax.Statement

/-- The derived reader of a statement, which needs every field. -/
@[instance_reducible] def Syntax.Statement.derivedFromJson : Lean.FromJson Syntax.Statement := inferInstance

/-- The fields of statement constructors that the frontend writes only when they differ from
their default, so the records of statements without them keep the form that they had before
the field existed: each constructor's JSON name, the field, and its default. -/
def Syntax.Statement.defaultFields : List (String × String × Lean.Json) :=
  [("select", "subqueries", .arr #[]), ("insert", "subqueries", .arr #[]), ("update", "subqueries", .arr #[]),
   ("delete", "subqueries", .arr #[]), ("update", "alias", .null), ("delete", "alias", .null),
   ("select", "having", .null), ("select", "distinct", .bool false),
   ("select", "compound", .null), ("createTable", "temporary", .null),
   ("createView", "temporary", .null), ("createTrigger", "temporary", .null),
   ("createTrigger", "targetSchema", .null)] ++
  ["createView", "createTable", "createIndex", "addColumn",
   "renameTable", "renameColumn", "dropColumn", "dropTable",
   "dropView", "dropIndex", "insert", "insertSelect",
   "update", "delete", "pragma", "createTrigger",
   "dropTrigger"].map fun name => (name, "schema", .null)

/-- The JSON of a statement with each missing field of {name}`Syntax.Statement.defaultFields`
added with its default to the object of its constructor. Any other JSON stays as it is, so the
derived reader reports its own error for it. -/
def Syntax.Statement.withDefaultFields (json : Lean.Json) : Lean.Json :=
  Syntax.withDefaultFieldsJson Syntax.Statement.defaultFields json

/-- The derived writer of a statement, which writes every field. -/
@[instance_reducible] def Syntax.Statement.derivedToJson : Lean.ToJson Syntax.Statement := inferInstance

/-- The JSON of a statement without each field of {name}`Syntax.Statement.defaultFields` that
has its default, the form that the frontend writes ({name}`Syntax.Statement.withDefaultFields`
reads it back). -/
def Syntax.Statement.withoutDefaultFields (json : Lean.Json) : Lean.Json :=
  Syntax.withoutDefaultFieldsJson Syntax.Statement.defaultFields json

/-- Write a statement ({name}`Syntax.Statement.derivedToJson`) without its default fields
({name}`Syntax.Statement.withoutDefaultFields`). Keep the original string for plain
{lit}`BEGIN`, which had no fields. -/
instance (priority := high) : Lean.ToJson Syntax.Statement where
  toJson
    | .begin .plain => .str "begin"
    | statement => Syntax.Statement.withoutDefaultFields (Syntax.Statement.derivedToJson.toJson statement)

/-- Read a statement ({name}`Syntax.Statement.derivedFromJson`), with each missing default field
read as its default ({name}`Syntax.Statement.withDefaultFields`). The original
{lit}`"begin"` string has no explicit access mode. -/
instance (priority := high) : Lean.FromJson Syntax.Statement where
  fromJson?
    | .str "begin" => .ok (.begin .plain)
    | json => Syntax.Statement.derivedFromJson.fromJson? (Syntax.Statement.withDefaultFields json)

end Belay.Sqlite.Model
