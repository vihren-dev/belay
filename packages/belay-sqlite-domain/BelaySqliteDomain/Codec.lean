module

public import BelaySqliteDomain.Codec.Syntax
public import BelaySqliteDomain.Resolution.Exec
public import Lean.Expr
public import Lean.Level
public import Lean.ToExpr
import Lean.DocString.Syntax
meta import Lean.Parser.Term

public section

set_option doc.verso true

/-! Encode domain data as kernel terms and preparation diagnostics as JSON.
Use {module}`BelaySqliteDomain.Codec.Syntax` for JSON of written statements alone. -/

namespace Belay.Sqlite.Model

deriving instance Lean.FromJson, Lean.ToJson for Value, Row

deriving instance Lean.ToExpr for Identifier

-- Decoded values become closed kernel terms without elaborating generated source.
-- One command per type: a combined `deriving instance` treats its types as one group.
deriving instance Lean.ToExpr for Value
deriving instance Lean.ToExpr for Row

/-! The codec builds kernel terms for resolved JSON function names.
Keeping the encoder here lets the core model avoid the Lean compiler API. -/

deriving instance Lean.ToExpr for Resolved.JsonFunction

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
deriving instance Lean.ToExpr for Syntax.BeginMode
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

end Belay.Sqlite.Model
