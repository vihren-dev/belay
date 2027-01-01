module

public import BelaySqliteDomain.Resolution.Ddl.ColumnChanges
public import BelaySqliteDomain.Resolution.Ddl.DefinitionResolution
public import BelaySqliteDomain.Resolution.Ddl.Drops
public import BelaySqliteDomain.Resolution.Ddl.Pragma
public import BelaySqliteDomain.Resolution.Ddl.RenameDispatch
public import BelaySqliteDomain.Resolution.Ddl.StatementResolve
public import BelaySqliteDomain.Resolution.Select.SelectResolution
public import BelaySqliteDomain.Resolution.Select.SyntaxExpressions
public import BelaySqliteDomain.Resolution.Write.InsertQueries
public import BelaySqliteDomain.Resolution.Write.RowWrites
public import BelaySqliteDomain.Resolution.Write.TriggerClosure
public import BelaySqliteDomain.Resolution.Write.TriggerDefinitions
import BelaySqliteDomain.Resolution.StatementAttr
import BelaySqliteDomain.Resolution.TracedAttr
import BelaySqliteDomain.Resolution.Write.ResolutionLaws
import all BelaySqliteDomain.Resolution.Ddl.StatementResolve
import all BelaySqliteDomain.Resolution.Scope.ReadEnvironment
import all BelaySqliteDomain.Resolution.Scope.Context
import all BelaySqliteDomain.Resolution.Scope.Traced
import all BelaySqliteDomain.Resolution.Select.SelectResolution
import all BelaySqliteDomain.Resolution.Write.Assignments
import all BelaySqliteDomain.Resolution.Write.RowWrites
import all BelaySqliteDomain.Resolution.Write.TriggerClosure

public section

set_option doc.verso true

/-! Resolution equations for changes to tables, indexes, views and triggers. -/

namespace Belay.Sqlite.Model

/-- Successful single-image resolution used the local resolver.
Proof sketch: the destination guard can only return a restriction. -/
theorem resolveStatement_local {context : ResolveContext} {state : ResolveState}
    {statement : Syntax.Statement} {result : Resolved.Statement × ResolveState}
    (ok : resolveStatement context state statement = .ok result) :
    (resolveStatementRun context state statement).drop = .ok result := by
  unfold resolveStatement resolveStatementTraced at ok
  split at ok
  · contradiction
  · exact ok

/-- A trigger accepted by the single-image resolver has neither a TEMP
declaration nor a qualified target. Proof sketch: each explicit destination
is declined before catalog resolution. -/
theorem resolveStatement_trigger_local {context : ResolveContext} {state : ResolveState}
    {name : Identifier} {trigger : CatalogTrigger} {result : Resolved.Statement × ResolveState}
    (ok : resolveStatement context state
      (.createTrigger name false trigger.time trigger.event trigger.table trigger.condition trigger.body
        none (if trigger.temporary then some Schemas.tempName else none) trigger.targetSchema) = .ok result) :
    trigger.temporary = false ∧ trigger.targetSchema = none := by
  cases temp : trigger.temporary <;> cases target : trigger.targetSchema <;>
    simp [temp, target, resolveStatement, resolveStatementTraced, Syntax.Statement.needsDestination] at ok ⊢

/-- CREATE TABLE uses resolveCreateTableIf on the current catalog with the owner named by the read environment at its focus, defaulting to MAIN.
Proof sketch: both sides are equal by definition. -/
@[statement_arms] theorem resolveLocal_createTable (context : ResolveContext) (state : ResolveState) (env : ReadEnvironment)
    (name : Identifier) (columns : List Syntax.ColumnDefinition) (constraints : List Syntax.TableConstraint)
    (options : Syntax.TableOptions) (ifNotExists : Bool)
    (schema temporary : Option Identifier) :
    (resolveStatementRun context state (.createTable name columns constraints options ifNotExists schema temporary) env).drop =
      state.withCatalog (resolveCreateTableIf context state.catalog name columns constraints options ifNotExists
        (env.name (env.focus.getD .main))) := by rfl

/-- CREATE TABLE resolves against the catalog of the state, with {name}`resolveCreateTableIf` for the
clause {lit}`IF NOT EXISTS`. Proof sketch: both sides are equal by definition. -/
@[statement_arms] theorem resolveStatement_createTable (context : ResolveContext) (state : ResolveState)
    (name : Identifier) (columns : List Syntax.ColumnDefinition) (constraints : List Syntax.TableConstraint)
    (options : Syntax.TableOptions) (ifNotExists : Bool) :
    resolveStatement context state (.createTable name columns constraints options ifNotExists) =
      state.withCatalog (resolveCreateTableIf context state.catalog name columns constraints options ifNotExists) := by rfl

/-- CREATE INDEX resolves against the catalog of the state, with {name}`resolveCreateIndexIf` for the
clause {lit}`IF NOT EXISTS`. Proof sketch: both sides are equal by definition. -/
@[statement_arms] theorem resolveLocal_createIndex (context : ResolveContext) (state : ResolveState) (env : ReadEnvironment)
    (name : Identifier) (unique : Bool) (table : Identifier) (terms : List Syntax.OrderTerm)
    (filter : Option Syntax.Expr) (ifNotExists : Bool)
    (schema : Option Identifier) :
    (resolveStatementRun context state (.createIndex name unique table terms filter ifNotExists schema) env).drop =
      state.withCatalog (resolveCreateIndexIf context state.catalog name unique table terms filter ifNotExists) := by rfl

/-- Unqualified CREATE INDEX uses the index resolver on the current catalog. Proof sketch: the destination guard reduces to false. -/
@[statement_arms] theorem resolveStatement_createIndex (context : ResolveContext) (state : ResolveState)
    (name : Identifier) (unique : Bool) (table : Identifier) (terms : List Syntax.OrderTerm)
    (filter : Option Syntax.Expr) (ifNotExists : Bool) :
    resolveStatement context state (.createIndex name unique table terms filter ifNotExists) =
      state.withCatalog (resolveCreateIndexIf context state.catalog name unique table terms filter ifNotExists) := by rfl

/-- ALTER TABLE RENAME TO resolves against the catalog of the state. Proof sketch: both sides are equal by definition. -/
@[statement_arms] theorem resolveLocal_renameTable (context : ResolveContext) (state : ResolveState) (env : ReadEnvironment)
    (table newName : Identifier)
    (schema : Option Identifier) :
    (resolveStatementRun context state (.renameTable table newName schema) env).drop =
      state.withCatalog (resolveRenameTable context state.catalog table newName env) := by rfl

/-- ALTER TABLE RENAME TO resolves against the catalog of the state. Proof sketch: both sides are equal by definition. -/
@[statement_arms] theorem resolveStatement_renameTable (context : ResolveContext) (state : ResolveState)
    (table newName : Identifier) :
    resolveStatement context state (.renameTable table newName) =
      state.withCatalog (resolveRenameTable context state.catalog table newName) := by rfl

/-- ALTER TABLE RENAME COLUMN resolves against the catalog of the state. Proof sketch: both sides are equal by definition. -/
@[statement_arms] theorem resolveLocal_renameColumn (context : ResolveContext) (state : ResolveState) (env : ReadEnvironment)
    (table column newName : Identifier) (columnToken : String) (quoted : Bool)
    (schema : Option Identifier) :
    (resolveStatementRun context state (.renameColumn table column newName columnToken quoted schema) env).drop =
      state.withCatalog (resolveRenameColumn context state.catalog table column newName columnToken quoted env) := by rfl

/-- ALTER TABLE RENAME COLUMN resolves against the catalog of the state. Proof sketch: both sides are equal by definition. -/
@[statement_arms] theorem resolveStatement_renameColumn (context : ResolveContext) (state : ResolveState)
    (table column newName : Identifier) (columnToken : String) (quoted : Bool) :
    resolveStatement context state (.renameColumn table column newName columnToken quoted) =
      state.withCatalog (resolveRenameColumn context state.catalog table column newName columnToken quoted) := by rfl

/-- ALTER TABLE DROP COLUMN resolves against the catalog of the state. Proof sketch: both sides are equal by definition. -/
@[statement_arms] theorem resolveLocal_dropColumn (context : ResolveContext) (state : ResolveState) (env : ReadEnvironment)
    (table column : Identifier) (columnToken : String)
    (schema : Option Identifier) :
    (resolveStatementRun context state (.dropColumn table column columnToken schema) env).drop =
      state.withCatalog (resolveDropColumn context state.catalog table column columnToken env) := by rfl

/-- ALTER TABLE DROP COLUMN resolves against the catalog of the state. Proof sketch: both sides are equal by definition. -/
@[statement_arms] theorem resolveStatement_dropColumn (context : ResolveContext) (state : ResolveState)
    (table column : Identifier) (columnToken : String) :
    resolveStatement context state (.dropColumn table column columnToken) =
      state.withCatalog (resolveDropColumn context state.catalog table column columnToken) := by rfl

/-- DROP TABLE is a write: it checks the foreign keys of the state. Proof sketch: both sides are equal by definition. -/
@[statement_arms] theorem resolveLocal_dropTable (context : ResolveContext) (state : ResolveState) (env : ReadEnvironment)
    (name : Identifier) (ifExists : Bool)
    (schema : Option Identifier) :
    (resolveStatementRun context state (.dropTable name ifExists schema) env).drop =
      state.withWrite context (resolveDropTable state.catalog name ifExists) env := by rfl

/-- DROP TABLE is a write: it checks the foreign keys of the state. Proof sketch: both sides are equal by definition. -/
@[statement_arms] theorem resolveStatement_dropTable (context : ResolveContext) (state : ResolveState)
    (name : Identifier) (ifExists : Bool) :
    resolveStatement context state (.dropTable name ifExists) =
      state.withWrite context (resolveDropTable state.catalog name ifExists) := by rfl

/-- DROP VIEW resolves against the catalog of the state. Proof sketch: both sides are equal by definition. -/
@[statement_arms] theorem resolveLocal_dropView (context : ResolveContext) (state : ResolveState) (env : ReadEnvironment)
    (name : Identifier) (ifExists : Bool)
    (schema : Option Identifier) :
    (resolveStatementRun context state (.dropView name ifExists schema) env).drop =
      state.withCatalog (resolveDropView state.catalog name ifExists) := by rfl

/-- DROP VIEW resolves against the catalog of the state. Proof sketch: both sides are equal by definition. -/
@[statement_arms] theorem resolveStatement_dropView (context : ResolveContext) (state : ResolveState)
    (name : Identifier) (ifExists : Bool) :
    resolveStatement context state (.dropView name ifExists) =
      state.withCatalog (resolveDropView state.catalog name ifExists) := by rfl

/-- DROP INDEX resolves against the catalog of the state. Proof sketch: both sides are equal by definition. -/
@[statement_arms] theorem resolveLocal_dropIndex (context : ResolveContext) (state : ResolveState) (env : ReadEnvironment)
    (name : Identifier) (ifExists : Bool)
    (schema : Option Identifier) :
    (resolveStatementRun context state (.dropIndex name ifExists schema) env).drop =
      state.withCatalog (resolveDropIndex state.catalog name ifExists) := by rfl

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

/-- For every context, state and statement, erasing visits preserves the complete
result and trace of {name}`resolveStatementTraced`, including a failing name and
the diagnostic path. Proof sketch: split on the destination check. Both branches
project the same resolver run or the same immediate refusal. -/
theorem resolveWithEvidence_erase (context : ResolveContext) (state : ResolveState)
    (statement : Syntax.Statement) :
    ((resolveWithEvidence context state statement).drop, (resolveWithEvidence context state statement).trace) =
      resolveStatementTraced context state statement := by
  unfold resolveWithEvidence resolveStatementTraced
  split <;> rfl

/-- If a statement reports a prepare error, it is exactly the error constructor
with that payload. Proof sketch: only that constructor reports an error. -/
theorem Resolved.Statement.of_prepareError (s : Resolved.Statement) (error : PrepareError)
    (reported : s.prepareError? = some error) : s = .prepareError error := by
  cases s <;> simp_all [Resolved.Statement.prepareError?]

/-- BEGIN always succeeds. It keeps the saved catalog when there is one, else it saves the current
catalog. Proof sketch: both sides are equal by definition. -/
@[statement_arms] theorem resolveLocal_begin (context : ResolveContext) (state : ResolveState) (env : ReadEnvironment)
    (mode : Syntax.BeginMode := .plain) :
    (resolveStatementRun context state (.begin mode) env).drop = .ok (.begin, { state with saved := state.saved.getD state.catalog }) := by rfl

/-- BEGIN retains a saved catalog or saves the current one. Proof sketch: both sides agree by definition. -/
@[statement_arms] theorem resolveStatement_begin (context : ResolveContext) (state : ResolveState)
    (mode : Syntax.BeginMode := .plain) :
    resolveStatement context state (.begin mode) = .ok (.begin, { state with saved := state.saved.getD state.catalog }) := by rfl

/-- COMMIT always succeeds and drops the saved catalog, whether there is one or not. Proof sketch: both
sides are equal by definition. -/
@[statement_arms] theorem resolveLocal_commit (context : ResolveContext) (state : ResolveState) (env : ReadEnvironment) :
    (resolveStatementRun context state .commit env).drop = .ok (.commit, { state with saved := none }) := by rfl

/-- COMMIT clears the saved catalog. Proof sketch: both sides agree by definition. -/
@[statement_arms] theorem resolveStatement_commit (context : ResolveContext) (state : ResolveState) :
    resolveStatement context state .commit = .ok (.commit, { state with saved := none }) := by rfl

/-- ROLLBACK always succeeds. It restores the saved catalog when there is one, keeps the current catalog
otherwise, and drops the saved catalog in both cases. Proof sketch: both sides are equal by definition. -/
@[statement_arms] theorem resolveLocal_rollback (context : ResolveContext) (state : ResolveState) (env : ReadEnvironment) :
    (resolveStatementRun context state .rollback env).drop =
      .ok (.rollback, { state with catalog := state.saved.getD state.catalog, saved := none }) := by rfl

/-- ROLLBACK restores the saved catalog if present and clears the snapshot. Proof sketch: both sides agree by definition. -/
@[statement_arms] theorem resolveStatement_rollback (context : ResolveContext) (state : ResolveState) :
    resolveStatement context state .rollback =
      .ok (.rollback, { state with catalog := state.saved.getD state.catalog, saved := none }) := by rfl

/-- A pragma resolves with {name}`resolveStatementPragma`. Proof sketch: both sides are equal by definition. -/
@[statement_arms] theorem resolveLocal_pragma (context : ResolveContext) (state : ResolveState) (env : ReadEnvironment)
    (pragma : Syntax.Pragma) (schema : Option Identifier) :
    (resolveStatementRun context state (.pragma pragma schema) env).drop = resolveStatementPragma context state pragma env := by rfl

/-- Unqualified pragmas use the single-image resolver.
Proof sketch: the destination guard reduces to false. -/
@[statement_arms] theorem resolveStatement_pragma (context : ResolveContext) (state : ResolveState)
    (pragma : Syntax.Pragma) :
    resolveStatement context state (.pragma pragma) = resolveStatementPragma context state pragma := by rfl

/-- CREATE VIEW uses resolveCreateView on the current catalog with the optional owner named by the focus of the read environment.
Proof sketch: both sides are equal by definition. -/
@[statement_arms] theorem resolveLocal_createView (context : ResolveContext) (state : ResolveState) (env : ReadEnvironment)
    (name : Identifier) (ifNotExists : Bool) (columns : Option (List Identifier)) (query : Syntax.Subquery)
    (subqueries : List Syntax.Subquery)
    (schema temporary : Option Identifier) :
    (resolveStatementRun context state (.createView name ifNotExists columns query subqueries schema temporary) env).drop =
      state.withCatalog (resolveCreateView state.catalog name ifNotExists { columns, query, subqueries }
        (env.focus.map env.name)) := by rfl

/-- CREATE VIEW resolves against the catalog of the state. Proof sketch: both sides are equal by definition. -/
@[statement_arms] theorem resolveStatement_createView (context : ResolveContext) (state : ResolveState)
    (name : Identifier) (ifNotExists : Bool) (columns : Option (List Identifier)) (query : Syntax.Subquery)
    (subqueries : List Syntax.Subquery) :
    resolveStatement context state (.createView name ifNotExists columns query subqueries) =
      state.withCatalog (resolveCreateView state.catalog name ifNotExists { columns, query, subqueries }) := by rfl

/-- ADD COLUMN uses resolveAddColumn on the current catalog with the foreign key setting and the owner named by the read environment at its focus, defaulting to MAIN.
Proof sketch: both sides are equal by definition. -/
@[statement_arms] theorem resolveLocal_addColumn (context : ResolveContext) (state : ResolveState) (env : ReadEnvironment)
    (table : Identifier) (column : Syntax.ColumnDefinition)
    (schema : Option Identifier) :
    (resolveStatementRun context state (.addColumn table column schema) env).drop =
      state.withCatalog (resolveAddColumn context state.catalog state.foreignKeys table column
        (env.name (env.focus.getD .main))) := by rfl

/-- Unqualified ADD COLUMN uses the current catalog and foreign key setting with MAIN as owner. Proof sketch: the destination guard reduces to false. -/
@[statement_arms] theorem resolveStatement_addColumn (context : ResolveContext) (state : ResolveState)
    (table : Identifier) (column : Syntax.ColumnDefinition) :
    resolveStatement context state (.addColumn table column) =
      state.withCatalog (resolveAddColumn context state.catalog state.foreignKeys table column) := by rfl

/-- CREATE TRIGGER resolves against the catalog of the state. Proof sketch: both sides are equal by definition. -/
@[statement_arms] theorem resolveLocal_createTrigger (context : ResolveContext) (state : ResolveState) (env : ReadEnvironment)
    (name : Identifier) (ifNotExists : Bool) (time : Syntax.TriggerTime) (event : Syntax.TriggerEvent)
    (table : Identifier) (condition : Option Syntax.Expr) (body : List Syntax.BodyStatement)
    (schema temporary targetSchema : Option Identifier) :
    (resolveStatementRun context state (.createTrigger name ifNotExists time event table condition body schema temporary targetSchema) env).drop =
      state.withCatalog (resolveCreateTrigger state.catalog name ifNotExists
        { table, time, event, condition, body, temporary := env.focus == some .temp, targetSchema }
        (env.triggerTarget state.catalog table targetSchema)) := by rfl

/-- Unqualified CREATE TRIGGER uses the trigger resolver on the current catalog. Proof sketch: the destination guard reduces to false. -/
@[statement_arms] theorem resolveStatement_createTrigger (context : ResolveContext) (state : ResolveState)
    (name : Identifier) (ifNotExists : Bool) (time : Syntax.TriggerTime) (event : Syntax.TriggerEvent)
    (table : Identifier) (condition : Option Syntax.Expr) (body : List Syntax.BodyStatement) :
    resolveStatement context state (.createTrigger name ifNotExists time event table condition body) =
      state.withCatalog (resolveCreateTrigger state.catalog name ifNotExists
        { table, time, event, condition, body }) := by rfl

/-- DROP TRIGGER resolves against the catalog of the state. Proof sketch: both sides are equal by definition. -/
@[statement_arms] theorem resolveLocal_dropTrigger (context : ResolveContext) (state : ResolveState) (env : ReadEnvironment)
    (name : Identifier) (ifExists : Bool)
    (schema : Option Identifier) :
    (resolveStatementRun context state (.dropTrigger name ifExists schema) env).drop =
      state.withCatalog (resolveDropTrigger state.catalog name ifExists) := by rfl

/-- DROP TRIGGER resolves against the catalog of the state. Proof sketch: both sides are equal by definition. -/
@[statement_arms] theorem resolveStatement_dropTrigger (context : ResolveContext) (state : ResolveState)
    (name : Identifier) (ifExists : Bool) :
    resolveStatement context state (.dropTrigger name ifExists) =
      state.withCatalog (resolveDropTrigger state.catalog name ifExists) := by rfl

/-- INSERT is a write: its CTEs and views are copied first, then the rows, conflicts and
{lit}`RETURNING` resolve. Proof sketch: unfold the entry point and the projection of the traced write with {lit}`traced_drop`; then both sides are equal by definition. -/
@[statement_arms] theorem resolveLocal_insert (context : ResolveContext) (state : ResolveState) (env : ReadEnvironment)
    (table : Identifier) (columns : Option (List Identifier)) (rows : List (List Syntax.Expr))
    (conflicts : List Syntax.ConflictClause) (algorithm : Option ConflictAlgorithm)
    (returning : List Syntax.ResultColumn) (subqueries : List Syntax.Subquery)
    (schema : Option Identifier) :
    (resolveStatementRun context state (.insert table columns rows conflicts algorithm returning subqueries schema) env).drop =
      state.withWrite context (resolveCommonTableWrite context state.catalog 6 table (fun _ => []) subqueries
        (fun index nested shapes => resolveInsert context state.catalog table columns
          (rows.map (List.map (Syntax.Expr.reindex index))) conflicts algorithm returning nested shapes none env) env) env := by
  simp only [resolveStatementRun, ResolveState.withWriteTraced,
    traced_drop]
  rfl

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
  simp only [resolveStatement, resolveStatementTraced, Syntax.Statement.needsDestination, Bool.false_eq_true, ↓reduceIte, Option.isSome_none, resolveStatementRun, ResolveState.withWriteTraced,
    traced_drop]
  rfl

/-- INSERT from a query is a write whose resolution is {name}`resolveInsertQueryTraced`. Proof sketch:
unfold the entry point and the projection of the traced write with {lit}`traced_drop`; then both sides are
equal by definition. -/
@[statement_arms] theorem resolveLocal_insertSelect (context : ResolveContext) (state : ResolveState) (env : ReadEnvironment)
    (table : Identifier) (columns : Option (List Identifier)) (body : Syntax.SelectBody)
    (conflicts : List Syntax.ConflictClause) (algorithm : Option ConflictAlgorithm)
    (returning : List Syntax.ResultColumn)
    (schema : Option Identifier) :
    (resolveStatementRun context state (.insertSelect table columns body conflicts algorithm returning schema) env).drop =
      state.withWrite context
        (resolveInsertQueryTraced context state.catalog table columns body conflicts algorithm returning env).drop env := by
  simp only [resolveStatementRun, ResolveState.withWriteTraced,
    traced_drop]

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
  simp only [resolveStatement, resolveStatementTraced, Syntax.Statement.needsDestination, Bool.false_eq_true, ↓reduceIte, Option.isSome_none, resolveStatementRun, ResolveState.withWriteTraced,
    traced_drop]

/-- UPDATE is a write with an optional alias for the assignments and filter: its CTEs and views are copied first, then the assignments, filter and
{lit}`RETURNING` resolve. Proof sketch: unfold the entry point and the projection of the traced write with {lit}`traced_drop`; then both sides are equal by definition. -/
@[statement_arms] theorem resolveLocal_update (context : ResolveContext) (state : ResolveState) (env : ReadEnvironment)
    (table : Identifier) (assignments : List (Identifier × Syntax.Expr)) (filter : Option Syntax.Expr)
    (returning : List Syntax.ResultColumn) (subqueries : List Syntax.Subquery) (alias : Option Identifier)
    (schema : Option Identifier) :
    (resolveStatementRun context state (.update table assignments filter returning subqueries alias schema) env).drop =
      state.withWrite context (resolveCommonTableWrite context state.catalog 4 table
        (fun shape => writtenScope table alias none shape env) subqueries
        (fun index nested shapes => resolveUpdate context state.catalog table alias
          (assignments.map fun (name, value) => (name, value.reindex index))
          (filter.map (Syntax.Expr.reindex index)) returning nested shapes none env) env) env := by
  simp only [resolveStatementRun, ResolveState.withWriteTraced,
    traced_drop]
  rfl

/-- Unqualified UPDATE resolves the write with the alias, assignments, filter and returning expressions in the current catalog. Proof sketch: the destination guard reduces to false. -/
@[statement_arms] theorem resolveStatement_update (context : ResolveContext) (state : ResolveState)
    (table : Identifier) (assignments : List (Identifier × Syntax.Expr)) (filter : Option Syntax.Expr)
    (returning : List Syntax.ResultColumn) (subqueries : List Syntax.Subquery) (alias : Option Identifier) :
    resolveStatement context state (.update table assignments filter returning subqueries alias) =
      state.withWrite context (resolveCommonTableWrite context state.catalog 4 table (writtenScope table alias none) subqueries
        (fun index => resolveUpdate context state.catalog table alias
          (assignments.map fun (name, value) => (name, value.reindex index))
          (filter.map (Syntax.Expr.reindex index)) returning)) := by
  simp only [resolveStatement, resolveStatementTraced, Syntax.Statement.needsDestination, Bool.false_eq_true, ↓reduceIte, Option.isSome_none, resolveStatementRun, ResolveState.withWriteTraced,
    traced_drop]
  rfl

/-- DELETE is a write with an optional alias for the filter: its CTEs and views are copied first, then the filter and {lit}`RETURNING`
resolve. Proof sketch: unfold the entry point and the projection of the traced write with {lit}`traced_drop`; then both sides are equal by definition. -/
@[statement_arms] theorem resolveLocal_delete (context : ResolveContext) (state : ResolveState) (env : ReadEnvironment)
    (table : Identifier) (filter : Option Syntax.Expr) (returning : List Syntax.ResultColumn)
    (subqueries : List Syntax.Subquery) (alias : Option Identifier)
    (schema : Option Identifier) :
    (resolveStatementRun context state (.delete table filter returning subqueries alias schema) env).drop =
      state.withWrite context (resolveCommonTableWrite context state.catalog 3 table
        (fun shape => writtenScope table alias none shape env) subqueries
        (fun index nested shapes => resolveDelete context state.catalog table alias (filter.map (Syntax.Expr.reindex index))
          returning nested shapes none env) env) env := by
  simp only [resolveStatementRun, ResolveState.withWriteTraced,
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
  simp only [resolveStatement, resolveStatementTraced, Syntax.Statement.needsDestination, Bool.false_eq_true, ↓reduceIte, Option.isSome_none, resolveStatementRun, ResolveState.withWriteTraced,
    traced_drop]
  rfl

/-- SELECT resolves against the catalog of the state. Proof sketch: both sides are equal by definition. -/
@[statement_arms] theorem resolveLocal_select (context : ResolveContext) (state : ResolveState) (env : ReadEnvironment)
    (columns : List Syntax.ResultColumn) (source : Option Syntax.TableReference) (joins : List Syntax.Join)
    (filter : Option Syntax.Expr) (groupBy : List Syntax.Expr) (orderBy : List Syntax.OrderTerm)
    (limit offset : Option Syntax.Expr) (subqueries : List Syntax.Subquery) (having : Option Syntax.Expr)
    (distinct : Bool) (compound : Option Syntax.Compound) :
    (resolveStatementRun context state (.select columns source joins filter groupBy orderBy limit offset subqueries
      having distinct compound) env).drop =
      state.withCatalog (resolveSelect context state.catalog
        { columns, source, joins, filter, groupBy, orderBy, limit, offset, parent := none, having, distinct,
          compound } subqueries none env) := by rfl

/-- SELECT uses the query resolver on the current catalog. Proof sketch: both sides agree by definition. -/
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
