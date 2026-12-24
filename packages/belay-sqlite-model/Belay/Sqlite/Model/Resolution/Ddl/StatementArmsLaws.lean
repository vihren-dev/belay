module

public import Belay.Sqlite.Model.Resolution.Ddl.ColumnChanges
public import Belay.Sqlite.Model.Resolution.Ddl.DefinitionResolution
public import Belay.Sqlite.Model.Resolution.Ddl.Drops
public import Belay.Sqlite.Model.Resolution.Ddl.Pragma
public import Belay.Sqlite.Model.Resolution.Ddl.RenameDispatch
public import Belay.Sqlite.Model.Resolution.Ddl.StatementResolve
public import Belay.Sqlite.Model.Resolution.Select.SelectResolution
public import Belay.Sqlite.Model.Resolution.Select.SyntaxExpressions
public import Belay.Sqlite.Model.Resolution.Write.InsertQueries
public import Belay.Sqlite.Model.Resolution.Write.RowWrites
public import Belay.Sqlite.Model.Resolution.Write.TriggerClosure
public import Belay.Sqlite.Model.Resolution.Write.TriggerDefinitions
import Belay.Sqlite.Model.Resolution.StatementAttr
import Belay.Sqlite.Model.Resolution.TracedAttr
import Belay.Sqlite.Model.Resolution.Write.ResolutionLaws
import all Belay.Sqlite.Model.Resolution.Ddl.StatementResolve
import all Belay.Sqlite.Model.Resolution.Scope.Context
import all Belay.Sqlite.Model.Resolution.Scope.Traced
import all Belay.Sqlite.Model.Resolution.Select.SelectResolution
import all Belay.Sqlite.Model.Resolution.Write.Assignments
import all Belay.Sqlite.Model.Resolution.Write.RowWrites
import all Belay.Sqlite.Model.Resolution.Write.TriggerClosure

public section

set_option doc.verso true

/-! Resolution equations for changes to tables, indexes, views and triggers. -/

namespace Belay.Sqlite.Model

/-- CREATE TABLE resolves against the catalog of the state, with {name}`resolveCreateTableIf` for the
clause {lit}`IF NOT EXISTS`. Proof sketch: both sides are equal by definition. -/
@[statement_arms] theorem resolveStatement_createTable (context : ResolveContext) (state : ResolveState)
    (name : Identifier) (columns : List Syntax.ColumnDefinition) (constraints : List Syntax.TableConstraint)
    (options : Syntax.TableOptions) (ifNotExists : Bool) :
    resolveStatement context state (.createTable name columns constraints options ifNotExists) =
      state.withCatalog (resolveCreateTableIf context state.catalog name columns constraints options ifNotExists) := by rfl

/-- CREATE INDEX resolves against the catalog of the state, with {name}`resolveCreateIndexIf` for the
clause {lit}`IF NOT EXISTS`. Proof sketch: both sides are equal by definition. -/
@[statement_arms] theorem resolveStatement_createIndex (context : ResolveContext) (state : ResolveState)
    (name : Identifier) (unique : Bool) (table : Identifier) (terms : List Syntax.OrderTerm)
    (filter : Option Syntax.Expr) (ifNotExists : Bool) :
    resolveStatement context state (.createIndex name unique table terms filter ifNotExists) =
      state.withCatalog (resolveCreateIndexIf context state.catalog name unique table terms filter ifNotExists) := by rfl

/-- ALTER TABLE RENAME TO resolves against the catalog of the state. Proof sketch: both sides are equal by definition. -/
@[statement_arms] theorem resolveStatement_renameTable (context : ResolveContext) (state : ResolveState)
    (table newName : Identifier) :
    resolveStatement context state (.renameTable table newName) =
      state.withCatalog (resolveRenameTable context state.catalog table newName) := by rfl

/-- ALTER TABLE RENAME COLUMN resolves against the catalog of the state. Proof sketch: both sides are equal by definition. -/
@[statement_arms] theorem resolveStatement_renameColumn (context : ResolveContext) (state : ResolveState)
    (table column newName : Identifier) (columnToken : String) (quoted : Bool) :
    resolveStatement context state (.renameColumn table column newName columnToken quoted) =
      state.withCatalog (resolveRenameColumn context state.catalog table column newName columnToken quoted) := by rfl

/-- ALTER TABLE DROP COLUMN resolves against the catalog of the state. Proof sketch: both sides are equal by definition. -/
@[statement_arms] theorem resolveStatement_dropColumn (context : ResolveContext) (state : ResolveState)
    (table column : Identifier) (columnToken : String) :
    resolveStatement context state (.dropColumn table column columnToken) =
      state.withCatalog (resolveDropColumn context state.catalog table column columnToken) := by rfl

/-- DROP TABLE is a write: it checks the foreign keys of the state. Proof sketch: both sides are equal by definition. -/
@[statement_arms] theorem resolveStatement_dropTable (context : ResolveContext) (state : ResolveState)
    (name : Identifier) (ifExists : Bool) :
    resolveStatement context state (.dropTable name ifExists) =
      state.withWrite context (resolveDropTable state.catalog name ifExists) := by rfl

/-- DROP VIEW resolves against the catalog of the state. Proof sketch: both sides are equal by definition. -/
@[statement_arms] theorem resolveStatement_dropView (context : ResolveContext) (state : ResolveState)
    (name : Identifier) (ifExists : Bool) :
    resolveStatement context state (.dropView name ifExists) =
      state.withCatalog (resolveDropView state.catalog name ifExists) := by rfl

/-- DROP INDEX resolves against the catalog of the state. Proof sketch: both sides are equal by definition. -/
@[statement_arms] theorem resolveStatement_dropIndex (context : ResolveContext) (state : ResolveState)
    (name : Identifier) (ifExists : Bool) :
    resolveStatement context state (.dropIndex name ifExists) =
      state.withCatalog (resolveDropIndex state.catalog name ifExists) := by rfl

/-! The equations of {lit}`resolveStatement` for each form of a statement, in the shape that the
function had before the name trace. The function is the projection of
{lit}`resolveStatementTraced`; these equations restate its old body, so that proofs about
the resolution of a statement find the steps that they use. -/

/-- For every context, state and statement: the first component of {name}`resolveStatementTraced` is
{name}`resolveStatement`. Plain words: the trace entry point decides the statement as the untraced
function does, for success and for failure. Proof sketch: {name}`resolveStatement` is defined as that
component. -/
theorem resolveStatementTraced_fst (context : ResolveContext) (state : ResolveState)
    (statement : Syntax.Statement) :
    (resolveStatementTraced context state statement).1 = resolveStatement context state statement := by rfl

/-- BEGIN always succeeds. It keeps the saved catalog when there is one, else it saves the current
catalog. Proof sketch: both sides are equal by definition. -/
@[statement_arms] theorem resolveStatement_begin (context : ResolveContext) (state : ResolveState)
    (mode : Syntax.BeginMode := .plain) :
    resolveStatement context state (.begin mode) = .ok (.begin, { state with saved := state.saved.getD state.catalog }) := by rfl

/-- COMMIT always succeeds and drops the saved catalog, whether there is one or not. Proof sketch: both
sides are equal by definition. -/
@[statement_arms] theorem resolveStatement_commit (context : ResolveContext) (state : ResolveState) :
    resolveStatement context state .commit = .ok (.commit, { state with saved := none }) := by rfl

/-- ROLLBACK always succeeds. It restores the saved catalog when there is one, keeps the current catalog
otherwise, and drops the saved catalog in both cases. Proof sketch: both sides are equal by definition. -/
@[statement_arms] theorem resolveStatement_rollback (context : ResolveContext) (state : ResolveState) :
    resolveStatement context state .rollback =
      .ok (.rollback, { state with catalog := state.saved.getD state.catalog, saved := none }) := by rfl

/-- A pragma resolves with {name}`resolveStatementPragma`. Proof sketch: both sides are equal by definition. -/
@[statement_arms] theorem resolveStatement_pragma (context : ResolveContext) (state : ResolveState)
    (pragma : Syntax.Pragma) :
    resolveStatement context state (.pragma pragma) = resolveStatementPragma context state pragma := by rfl

/-- CREATE VIEW resolves against the catalog of the state. Proof sketch: both sides are equal by definition. -/
@[statement_arms] theorem resolveStatement_createView (context : ResolveContext) (state : ResolveState)
    (name : Identifier) (ifNotExists : Bool) (columns : Option (List Identifier)) (query : Syntax.Subquery)
    (subqueries : List Syntax.Subquery) :
    resolveStatement context state (.createView name ifNotExists columns query subqueries) =
      state.withCatalog (resolveCreateView state.catalog name ifNotExists { columns, query, subqueries }) := by rfl

/-- ALTER TABLE ADD COLUMN resolves against the catalog and the foreign key setting of the state. Proof sketch: both sides are equal by definition. -/
@[statement_arms] theorem resolveStatement_addColumn (context : ResolveContext) (state : ResolveState)
    (table : Identifier) (column : Syntax.ColumnDefinition) :
    resolveStatement context state (.addColumn table column) =
      state.withCatalog (resolveAddColumn context state.catalog state.foreignKeys table column) := by rfl

/-- CREATE TRIGGER resolves against the catalog of the state. Proof sketch: both sides are equal by definition. -/
@[statement_arms] theorem resolveStatement_createTrigger (context : ResolveContext) (state : ResolveState)
    (name : Identifier) (ifNotExists : Bool) (time : Syntax.TriggerTime) (event : Syntax.TriggerEvent)
    (table : Identifier) (condition : Option Syntax.Expr) (body : List Syntax.BodyStatement) :
    resolveStatement context state (.createTrigger name ifNotExists time event table condition body) =
      state.withCatalog (resolveCreateTrigger state.catalog name ifNotExists
        { table, time, event, condition, body }) := by rfl

/-- DROP TRIGGER resolves against the catalog of the state. Proof sketch: both sides are equal by definition. -/
@[statement_arms] theorem resolveStatement_dropTrigger (context : ResolveContext) (state : ResolveState)
    (name : Identifier) (ifExists : Bool) :
    resolveStatement context state (.dropTrigger name ifExists) =
      state.withCatalog (resolveDropTrigger state.catalog name ifExists) := by rfl

/-- INSERT is a write: its CTEs and views are copied first, then the rows, conflicts and
{lit}`RETURNING` resolve. Proof sketch: unfold the entry point and the projection of the traced write with {lit}`traced_drop`; then both sides are equal by definition. -/
@[statement_arms] theorem resolveStatement_insert (context : ResolveContext) (state : ResolveState)
    (table : Identifier) (columns : Option (List Identifier)) (rows : List (List Syntax.Expr))
    (conflicts : List Syntax.ConflictClause) (algorithm : Option ConflictAlgorithm)
    (returning : List Syntax.ResultColumn) (subqueries : List Syntax.Subquery) :
    resolveStatement context state (.insert table columns rows conflicts algorithm returning subqueries) =
      state.withWrite context (resolveCommonTableWrite context state.catalog 6 table (fun _ => []) subqueries
        (fun index => resolveInsert context state.catalog table columns
          (rows.map (List.map (Syntax.Expr.reindex index))) conflicts algorithm returning)) := by
  simp only [resolveStatement, resolveStatementTraced, resolveStatementRun, ResolveState.withWriteTraced,
    traced_drop]
  rfl

/-- INSERT from a query is a write whose resolution is {name}`resolveInsertQueryTraced`. Proof sketch:
unfold the entry point and the projection of the traced write with {lit}`traced_drop`; then both sides are
equal by definition. -/
@[statement_arms] theorem resolveStatement_insertSelect (context : ResolveContext) (state : ResolveState)
    (table : Identifier) (columns : Option (List Identifier)) (body : Syntax.SelectBody)
    (conflicts : List Syntax.ConflictClause) (algorithm : Option ConflictAlgorithm)
    (returning : List Syntax.ResultColumn) :
    resolveStatement context state (.insertSelect table columns body conflicts algorithm returning) =
      state.withWrite context
        (resolveInsertQueryTraced context state.catalog table columns body conflicts algorithm returning).drop := by
  simp only [resolveStatement, resolveStatementTraced, resolveStatementRun, ResolveState.withWriteTraced,
    traced_drop]

/-- UPDATE is a write with an optional alias for the assignments and filter: its CTEs and views are copied first, then the assignments, filter and
{lit}`RETURNING` resolve. Proof sketch: unfold the entry point and the projection of the traced write with {lit}`traced_drop`; then both sides are equal by definition. -/
@[statement_arms] theorem resolveStatement_update (context : ResolveContext) (state : ResolveState)
    (table : Identifier) (assignments : List (Identifier × Syntax.Expr)) (filter : Option Syntax.Expr)
    (returning : List Syntax.ResultColumn) (subqueries : List Syntax.Subquery) (alias : Option Identifier) :
    resolveStatement context state (.update table assignments filter returning subqueries alias) =
      state.withWrite context (resolveCommonTableWrite context state.catalog 4 table (writtenScope table alias none) subqueries
        (fun index => resolveUpdate context state.catalog table alias
          (assignments.map fun (name, value) => (name, value.reindex index))
          (filter.map (Syntax.Expr.reindex index)) returning)) := by
  simp only [resolveStatement, resolveStatementTraced, resolveStatementRun, ResolveState.withWriteTraced,
    traced_drop]
  rfl

/-- DELETE is a write with an optional alias for the filter: its CTEs and views are copied first, then the filter and {lit}`RETURNING`
resolve. Proof sketch: unfold the entry point and the projection of the traced write with {lit}`traced_drop`; then both sides are equal by definition. -/
@[statement_arms] theorem resolveStatement_delete (context : ResolveContext) (state : ResolveState)
    (table : Identifier) (filter : Option Syntax.Expr) (returning : List Syntax.ResultColumn)
    (subqueries : List Syntax.Subquery) (alias : Option Identifier) :
    resolveStatement context state (.delete table filter returning subqueries alias) =
      state.withWrite context (resolveCommonTableWrite context state.catalog 3 table (writtenScope table alias none) subqueries
        (fun index => resolveDelete context state.catalog table alias (filter.map (Syntax.Expr.reindex index))
          returning)) := by
  simp only [resolveStatement, resolveStatementTraced, resolveStatementRun, ResolveState.withWriteTraced,
    traced_drop]
  rfl

/-- SELECT resolves against the catalog of the state. Proof sketch: both sides are equal by definition. -/
@[statement_arms] theorem resolveStatement_select (context : ResolveContext) (state : ResolveState)
    (columns : List Syntax.ResultColumn) (source : Option Syntax.TableReference) (joins : List Syntax.Join)
    (filter : Option Syntax.Expr) (groupBy : List Syntax.Expr) (orderBy : List Syntax.OrderTerm)
    (limit offset : Option Syntax.Expr) (subqueries : List Syntax.Subquery) (having : Option Syntax.Expr)
    (distinct : Bool) (compound : Option Syntax.Compound) :
    resolveStatement context state (.select columns source joins filter groupBy orderBy limit offset subqueries
      having distinct compound) =
      state.withCatalog (resolveSelect context state.catalog
        { columns, source, joins, filter, groupBy, orderBy, limit, offset, parent := none, having, distinct,
          compound } subqueries) := by rfl

end Belay.Sqlite.Model
