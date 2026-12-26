module

public import Belay.Sqlite.Model.Forms.Exec -- shake: keep (ADR 0036 D4)
public import Belay.Sqlite.Model.Query.Exec -- shake: keep (ADR 0036 D4)
public import Belay.Sqlite.Model.Resolution.Exec -- shake: keep (ADR 0036 D4)
public import Belay.Sqlite.Model.Values.Exec -- shake: keep (ADR 0036 D4)
public import Lean.Data.Json.FromToJson.Basic
public import Lean.Expr
public import Lean.Level
public import Lean.ToExpr
import Belay.Sqlite.Model.Execution.Exec -- shake: keep (ADR 0036 D4)
import Lean.DocString.Syntax
meta import Lean.Parser.Term

public section

set_option doc.verso true

/-! The codec transports values, rows, syntax, catalogs and resolved statements.
Decoding constructs data. The kernel checks propositions about those values.

This module uses {module}`Lean.ToExpr` and {module}`Lean.Data.Json.FromToJson.Basic`
to encode the data defined in {module}`Belay.Sqlite.Model.Values.Core.Names`.
Programs that use the codec can import the executable definitions without the law modules. -/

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

deriving instance Lean.ToExpr for Identifier
deriving instance Lean.FromJson, Lean.ToJson for Value, Row

-- Decoded values become closed kernel terms without elaborating generated source.
-- One command per type: a combined `deriving instance` treats its types as one group.
deriving instance Lean.ToExpr for Value
deriving instance Lean.ToExpr for Row

/-! The codec builds kernel terms for resolved JSON function names.
Keeping the encoder here lets the core model avoid the Lean compiler API. -/

deriving instance Lean.ToExpr for Resolved.JsonFunction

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
deriving instance Lean.FromJson, Lean.ToJson, Lean.ToExpr for Syntax.BeginMode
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
   ("createTableAs", "temporary", .null), ("createTableAs", "subqueries", .arr #[]),
   ("createView", "temporary", .null), ("createTrigger", "temporary", .null),
   ("createTrigger", "targetSchema", .null)] ++
  ["createView", "createTable", "createTableAs", "createIndex", "addColumn",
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

deriving instance Lean.ToJson for DependentKind
deriving instance Lean.ToJson for DependentPhase

-- One command per type: a combined `deriving instance` treats its types as one group.
deriving instance Lean.ToExpr for Comparison
deriving instance Lean.ToExpr for ArithmeticOperator
deriving instance Lean.ToExpr for CompoundOperator
deriving instance Lean.ToExpr for Affinity
deriving instance Lean.ToExpr for ConflictAlgorithm
deriving instance Lean.ToExpr for CounterKind
deriving instance Lean.ToExpr for Syntax.QuoteKind
deriving instance Lean.ToExpr for Syntax.NameToken
deriving instance Lean.ToExpr for Syntax.SourceText
deriving instance Lean.ToExpr for Syntax.RaiseKind
deriving instance Lean.ToExpr for Syntax.Expr
deriving instance Lean.ToExpr for Syntax.ResultColumn
deriving instance Lean.ToExpr for Syntax.OrderTerm
deriving instance Lean.ToExpr for Syntax.DefaultExpression
deriving instance Lean.ToExpr for Syntax.ForeignKeyAction
deriving instance Lean.ToExpr for Syntax.ColumnConstraint
deriving instance Lean.ToExpr for Syntax.ColumnDefinition
deriving instance Lean.ToExpr for Syntax.TableConstraint
deriving instance Lean.ToExpr for Syntax.TableReference
deriving instance Lean.ToExpr for Syntax.Join
deriving instance Lean.ToExpr for Syntax.Compound
deriving instance Lean.ToExpr for Syntax.CommonTable
deriving instance Lean.ToExpr for Syntax.Subquery
deriving instance Lean.ToExpr for Syntax.SelectBody
deriving instance Lean.ToExpr for Syntax.ConflictAction
deriving instance Lean.ToExpr for Syntax.ConflictClause
deriving instance Lean.ToExpr for Syntax.TableOptions
deriving instance Lean.ToExpr for Syntax.TriggerTime
deriving instance Lean.ToExpr for Syntax.TriggerEvent
deriving instance Lean.ToExpr for Syntax.BodyStatement
deriving instance Lean.ToExpr for Syntax.PragmaSetting
deriving instance Lean.ToExpr for Syntax.Pragma
deriving instance Lean.ToExpr for Syntax.Statement

deriving instance Lean.ToExpr for TimeKeyword
deriving instance Lean.ToExpr for DefaultInsert
deriving instance Lean.ToExpr for Collation

deriving instance Lean.ToExpr for Resolved.DateFunction
deriving instance Lean.ToExpr for Resolved.TrimSide
deriving instance Lean.ToExpr for Resolved.ScalarFunction
deriving instance Lean.ToExpr for Resolved.Expr, Resolved.Arguments
deriving instance Lean.ToExpr for DefaultForm
deriving instance Lean.ToExpr for ColumnDefault
deriving instance Lean.ToExpr for LabelTarget
deriving instance Lean.ToExpr for LabelName
deriving instance Lean.ToExpr for CheckText
deriving instance Lean.ToExpr for CheckConstraint
deriving instance Lean.ToExpr for ForeignKey
deriving instance Lean.ToExpr for GeneratedColumn
deriving instance Lean.ToExpr for StrictType
deriving instance Lean.ToExpr for CatalogColumn
deriving instance Lean.ToExpr for CatalogTable
deriving instance Lean.ToExpr for KeyTerm
deriving instance Lean.ToExpr for IndexKey
deriving instance Lean.ToExpr for CatalogIndex
deriving instance Lean.ToExpr for CatalogTrigger
deriving instance Lean.ToExpr for CatalogView
deriving instance Lean.ToExpr for CatalogEntry
deriving instance Lean.ToExpr for CatalogObject
deriving instance Lean.ToExpr for Database

deriving instance Lean.ToExpr for DependentKind
deriving instance Lean.ToExpr for DependentPhase

deriving instance Lean.ToExpr for Resolved.Aggregate
deriving instance Lean.ToExpr for Resolved.Output
deriving instance Lean.ToExpr for Resolved.SortKey
deriving instance Lean.ToExpr for Resolved.SortTerm
deriving instance Lean.ToExpr for Resolved.JoinKind
deriving instance Lean.ToExpr for Resolved.PragmaRows
deriving instance Lean.ToExpr for Resolved.Source
deriving instance Lean.ToExpr for Resolved.QuerySource
deriving instance Lean.ToExpr for Resolved.Compound
deriving instance Lean.ToExpr for Resolved.Query
deriving instance Lean.ToExpr for Resolved.ConflictAction
deriving instance Lean.ToExpr for Resolved.ConflictClause
deriving instance Lean.ToExpr for Resolved.ConflictPolicy
deriving instance Lean.ToExpr for Resolved.Cell
deriving instance Lean.ToExpr for Resolved.SourceCell
deriving instance Lean.ToExpr for SchemaId
deriving instance Lean.ToExpr for Resolved.TriggerEvent
deriving instance Lean.ToExpr for Resolved.Step
deriving instance Lean.ToExpr for Resolved.Program
deriving instance Lean.ToExpr for Resolved.WriteRules

/-! Encode preparation errors, model restrictions and script issues as JSON.
The term encoders below let the kernel check limits, profiles, preparation
errors and resolved statements. -/

deriving instance Lean.ToJson for ViewError

deriving instance Lean.ToJson for DropColumnError
deriving instance Lean.ToJson for CommonTableError
deriving instance Lean.ToJson for ExprError

/-- A prepare error as JSON, in one flat form: a statement error as its own constructor, and an {name}`ExprError` as that error's constructor, so the wire form
does not show the split of the two types. For example, {lit}`no such table: t` is
{lit}`{"noSuchTable": {"name": "t"}}` and {lit}`no such column: a` is
{lit}`{"noSuchColumn": {"name": "a"}}`, the derived form of each constructor. -/
def PrepareError.toJson : PrepareError → Lean.Json
    | .unknownDatabase name => Lean.Json.mkObj [("unknownDatabase", Lean.Json.mkObj [("name", Lean.toJson name)])]
    | .temporaryQualified => .str "temporaryQualified"
    | .temporaryTriggerQualified => .str "temporaryTriggerQualified"
    | .foreignSchema isView object schema =>
      .mkObj [("foreignSchema", .mkObj [("isView", .bool isView), ("object", Lean.toJson object),
        ("schema", Lean.toJson schema)])]
    | .viewVariables => Lean.Json.str "viewVariables"
    | .tableExists name => Lean.Json.mkObj [("tableExists", Lean.Json.mkObj [("name", Lean.toJson name)])]
    | .viewExists name => Lean.Json.mkObj [("viewExists", Lean.Json.mkObj [("name", Lean.toJson name)])]
    | .indexNameUsed name => Lean.Json.mkObj [("indexNameUsed", Lean.Json.mkObj [("name", Lean.toJson name)])]
    | .tableNameUsed name => Lean.Json.mkObj [("tableNameUsed", Lean.Json.mkObj [("name", Lean.toJson name)])]
    | .indexExists name => Lean.Json.mkObj [("indexExists", Lean.Json.mkObj [("name", Lean.toJson name)])]
    | .noSuchTable name => Lean.Json.mkObj [("noSuchTable", Lean.Json.mkObj [("name", Lean.toJson name)])]
    | .noSuchView name => Lean.Json.mkObj [("noSuchView", Lean.Json.mkObj [("name", Lean.toJson name)])]
    | .useDropTable name => Lean.Json.mkObj [("useDropTable", Lean.Json.mkObj [("name", Lean.toJson name)])]
    | .useDropView name => Lean.Json.mkObj [("useDropView", Lean.Json.mkObj [("name", Lean.toJson name)])]
    | .noSuchIndex name => Lean.Json.mkObj [("noSuchIndex", Lean.Json.mkObj [("name", Lean.toJson name)])]
    | .tableMayNotBeDropped name =>
      Lean.Json.mkObj [("tableMayNotBeDropped", Lean.Json.mkObj [("name", Lean.toJson name)])]
    | .noSuchReferencedTable name =>
      Lean.Json.mkObj [("noSuchReferencedTable", Lean.Json.mkObj [("name", Lean.toJson name)])]
    | .foreignKeyMismatch child parent =>
      Lean.Json.mkObj [("foreignKeyMismatch", Lean.Json.mkObj [("child", Lean.toJson child), ("parent", Lean.toJson parent)])]
    | .noSuchTrigger name => Lean.Json.mkObj [("noSuchTrigger", Lean.Json.mkObj [("name", Lean.toJson name)])]
    | .triggerExists name => Lean.Json.mkObj [("triggerExists", Lean.Json.mkObj [("name", Lean.toJson name)])]
    | .viewModify name => Lean.Json.mkObj [("viewModify", Lean.Json.mkObj [("name", Lean.toJson name)])]
    | .viewNotIndexed => Lean.Json.str "viewNotIndexed"
    | .viewAddColumn => Lean.Json.str "viewAddColumn"
    | .renameTargetTaken name => Lean.Json.mkObj [("renameTargetTaken", Lean.Json.mkObj [("name", Lean.toJson name)])]
    | .viewNotAltered name => Lean.Json.mkObj [("viewNotAltered", Lean.Json.mkObj [("name", Lean.toJson name)])]
    | .viewColumnsNotRenamed name =>
      Lean.Json.mkObj [("viewColumnsNotRenamed", Lean.Json.mkObj [("name", Lean.toJson name)])]
    | .renameNoSuchColumn token => Lean.Json.mkObj [("renameNoSuchColumn", Lean.Json.mkObj [("token", Lean.toJson token)])]
    | .viewTrigger before name =>
      Lean.Json.mkObj [("viewTrigger", Lean.Json.mkObj [("before", Lean.toJson before), ("name", Lean.toJson name)])]
    | .dropColumn error => Lean.Json.mkObj [("dropColumn", Lean.toJson error)]
    | .dependentObject kind name phase error =>
      Lean.Json.mkObj [("dependentObject", Lean.Json.mkObj [("kind", Lean.toJson kind), ("name", Lean.toJson name),
        ("phase", Lean.toJson phase), ("error", error.toJson)])]
    | .expression error => Lean.toJson error

/-- Encode a preparation error with {name}`PrepareError.toJson` when writing a script issue. -/
instance : Lean.ToJson PrepareError := ⟨PrepareError.toJson⟩

/-- A model restriction as JSON: the statement index, the path, the message that users
read as {lit}`reason`, and the stable id of its kind as {lit}`restriction`. -/
instance : Lean.ToJson Restriction where
  toJson restriction := Lean.Json.mkObj [("statement", Lean.toJson restriction.statement),
    ("path", Lean.toJson restriction.path), ("reason", Lean.toJson restriction.reason),
    ("restriction", Lean.toJson restriction.kind.id)]

deriving instance Lean.ToJson for ScriptIssue

deriving instance Lean.ToExpr for Limits
deriving instance Lean.ToExpr for Profile

deriving instance Lean.ToExpr for ViewError
deriving instance Lean.ToExpr for CommonTableError
deriving instance Lean.ToExpr for ExprError

deriving instance Lean.ToExpr for DropColumnError
deriving instance Lean.ToExpr for PrepareError

deriving instance Lean.ToExpr for Resolved.Statement

/-- The message for a function that fails while the statement runs, such as a JSON function
with malformed JSON. -/
def functionFailedMessage : String :=
  "a function of the statement failed, for example on malformed JSON; the model does not keep " ++
    "SQLite's message for it. Run the statement in the sqlite3 shell to see that message"

/-! The message of a statement that fails while it runs, as an elaboration error shows it. Where
the model keeps what SQLite's message says, the text is SQLite 3.51's, measured with the
{lit}`sqlite3` shell. A constraint failure names the constraint
({name}`Belay.Sqlite.Model.failingConstraints`), except in a write that can fire a trigger or
that checks foreign keys. A failed function has no such text, because the errors of the model do not keep
SQLite's message. -/

/-- The message for a constraint failure under ABORT, FAIL or ROLLBACK in a write that can fire
a trigger (also one whose WHEN is always false) or that checks foreign keys. It starts with SQLite's text for the result code
{lit}`SQLITE_CONSTRAINT` ({lit}`sqlite3_errstr`). SQLite's message for the statement also names
the constraint, for example {lit}`FOREIGN KEY constraint failed`; the model does not find the
constraint for such a write, so this text says so, and tells the user where to see SQLite's
message. This is the only place that gives the text. -/
def triggerOrKeyConstraintMessage : String :=
  "constraint failed; the model does not name the constraint that fails in a write that can fire " ++
    "a trigger or that checks foreign keys. Run the statement in the sqlite3 shell to see SQLite's message"

/-- The message for a constraint failure of the statement on the database at the clock value
with the counters and the values bound to its parameters:
{name}`triggerOrKeyConstraintMessage` for a write that can fire a trigger or that checks foreign
keys ({name}`Resolved.Statement.writeRules` is some), and otherwise SQLite's message for the
constraints of {name}`failingConstraints` ({name}`ConstraintReport.message`). -/
def constraintMessage (clock : Int) (counters : Counters) (parameters : List Value) (statement : Resolved.Statement) (database : Database) :
    String :=
  match statement.writeRules with
  | some _ => triggerOrKeyConstraintMessage
  | none => (failingConstraints clock counters parameters statement database).message database.catalog

/-- The message of the error of the statement on the database at the clock value, with the counters and the
values bound to its parameters, as SQLite
3.51 gives it where the model keeps what the message says:

* {name}`ExecutionError.prepare` gives SQLite's message of the prepare error
  ({name}`PrepareError.message`);
* {name}`ExecutionError.noActiveTransaction` gives SQLite's text for ROLLBACK, and for every
  other statement its text for COMMIT and END;
* a constraint failure gives {name}`constraintMessage`, which names the constraint except in a
  write that can fire a trigger or that checks foreign keys;
* {name}`ExecutionError.functionError` gives {name}`functionFailedMessage`, which is not
  SQLite's;
* {name}`ExecutionError.unmodeled` gives {name}`unmodeledHere`; a run ends at such a statement,
  so a failure of a run does not have it.

For example, {assert}`ExecutionError.integerOverflow.message 0 {} [] .commit {} = "integer overflow"`. -/
def ExecutionError.message (clock : Int) (counters : Counters) (parameters : List Value) (statement : Resolved.Statement)
    (database : Database) :
    ExecutionError → String
  | .unmodeled => unmodeledHere
  | .prepare error =>
    -- SQLite runs the STORED guard before rechecking the edited schema. Both errors
    -- have primary code 1 and leave the database unchanged. Only the message differs.
    if let .dependentObject .table name (.afterAddColumn true _) _ := error then
      if (database.catalog.findTable name).any (fun hit => !(database.rowsAt hit.1).isEmpty) then
        "cannot add a STORED column"
      else error.message
    else error.message
  | .transactionAlreadyActive => "cannot start a transaction within a transaction"
  | .noActiveTransaction => match statement with
    | .rollback => "cannot rollback - no transaction is active"
    | .createTableAs .. | .createTable .. | .createView .. | .createIndex .. | .createTrigger .. | .addColumn .. | .rewrite _ | .dropColumn .. | .drop .. | .begin | .commit
    | .insert .. | .upsert .. | .insertSelect .. | .update .. | .delete .. | .prepareError _ | .query .. | .setting .. =>
      "cannot commit - no transaction is active"
  | .constraintViolation | .constraintFail | .constraintRollback => constraintMessage clock counters parameters statement database
  | .databaseFull => "database or disk is full"
  | .integerOverflow => "integer overflow"
  | .datatypeMismatch => "datatype mismatch"
  | .functionError => functionFailedMessage
  | .nullColumnDefault => "Cannot add a NOT NULL column with default value NULL"
  | .nonConstantColumnDefault => "Cannot add a column with non-constant default"
  | .generatedColumn .stored => "cannot add a STORED column"
  | .generatedColumn .notNull => "NOT NULL constraint failed"
  | .generatedColumn .strictType => "constraint failed"
  | .generatedColumn .check | .checkColumnDefault => "CHECK constraint failed"
  | .referenceColumnDefault => "Cannot add a REFERENCES column with non-NULL default value"

end Belay.Sqlite.Model
