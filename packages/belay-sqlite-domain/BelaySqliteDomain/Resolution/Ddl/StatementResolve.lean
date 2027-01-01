module

public import BelaySqliteDomain.Resolution.Scope.ReadEnvironment

public import BelaySqliteDomain.Catalog.Exec -- shake: keep
public import BelaySqliteDomain.Forms.Exec -- shake: keep
public import BelaySqliteDomain.Resolution.Scope.Context
public import BelaySqliteDomain.Resolution.Scope.NameTrace
public import BelaySqliteDomain.Resolution.Scope.Traced
public import BelaySqliteDomain.Resolution.Write.TriggerProgram
public import BelaySqliteDomain.Values.Exec -- shake: keep
import BelaySqliteDomain.Resolution.Ddl.ColumnChanges
import BelaySqliteDomain.Resolution.Ddl.DefinitionResolution
import BelaySqliteDomain.Resolution.Ddl.Drops
import BelaySqliteDomain.Resolution.Ddl.Pragma
import BelaySqliteDomain.Resolution.Ddl.RenameDispatch
import BelaySqliteDomain.Resolution.Select.SelectResolution
import BelaySqliteDomain.Resolution.Select.SyntaxExpressions
import BelaySqliteDomain.Resolution.Write.Assignments
import BelaySqliteDomain.Resolution.Write.InsertQueries
import BelaySqliteDomain.Resolution.Write.RowWrites
import BelaySqliteDomain.Resolution.Write.TriggerClosure
import BelaySqliteDomain.Resolution.Write.TriggerDefinitions

public section

set_option doc.verso true

/-! {lit}`CREATE TABLE IF NOT EXISTS` and {lit}`CREATE INDEX IF NOT EXISTS` (ADR 0030, D3). SQLite
checks the name of the new object in the order of {lit}`resolveCreateTable` and
{lit}`resolveCreateIndex`; when the clause is present and the name check finds the object that
makes the statement a no-op, SQLite stops and reads nothing after the name. The no-op resolves to
{lit}`.drop []` with {lit}`catalog.drop []`, as a no-op of CREATE VIEW
does. Every other case resolves as without the clause. -/

namespace Belay.Sqlite.Model

/-- Whether {lit}`CREATE TABLE IF NOT EXISTS name` is a no-op on the catalog: the name is not
reserved (a reserved name is an error before the name check) and names a table or a view.
An index of the name stays an error, and a trigger has its own namespace. -/
def createTableKept (catalog : Catalog) (name : Identifier) : Bool :=
  !reservedName name && match catalog.find name with
    | some (_, { entry := .table _, .. }) | some (_, { entry := .view _, .. }) => true
    | some (_, { entry := .index _, .. }) | some (_, { entry := .trigger _, .. }) | none => false

/-- Whether {lit}`CREATE INDEX IF NOT EXISTS name ON tableName` is a no-op on the catalog: the
checks before the name pass (the table exists, and neither the table name nor the index name
is reserved), and the name is an index, whatever its table, terms, filter or uniqueness.
A table or a view of the name stays an error. -/
def createIndexKept (catalog : Catalog) (name tableName : Identifier) : Bool :=
  (catalog.findTable tableName).isSome && !reservedName tableName && !reservedName name &&
    match catalog.find name with
    | some (_, { entry := .index _, .. }) => true
    | some (_, { entry := .table _, .. }) | some (_, { entry := .view _, .. })
    | some (_, { entry := .trigger _, .. }) | none => false

/-- Resolve {lit}`CREATE TABLE`, with the clause {lit}`IF NOT EXISTS` when {lit}`ifNotExists`:
the no-op of {name}`createTableKept`, else {name}`resolveCreateTable`. -/
def resolveCreateTableIf (context : ResolveContext) (catalog : Catalog) (name : Identifier)
    (columns : List Syntax.ColumnDefinition) (constraints : List Syntax.TableConstraint)
    (options : Syntax.TableOptions) (ifNotExists : Bool)
    (owner : Identifier := Schemas.mainName) : StatementResolution :=
  if ifNotExists && createTableKept catalog name then .ok (.drop [], catalog.drop [])
  else resolveCreateTable context catalog name columns constraints options owner

/-- Resolve {lit}`CREATE INDEX`, with the clause {lit}`IF NOT EXISTS` when {lit}`ifNotExists`:
the no-op of {name}`createIndexKept`, else {name}`resolveCreateIndex`. -/
def resolveCreateIndexIf (context : ResolveContext) (catalog : Catalog) (name : Identifier) (unique : Bool)
    (tableName : Identifier) (terms : List Syntax.OrderTerm) (filter : Option Syntax.Expr)
    (ifNotExists : Bool) : StatementResolution :=
  if ifNotExists && createIndexKept catalog name tableName then .ok (.drop [], catalog.drop [])
  else resolveCreateIndex context catalog name unique tableName terms filter

/-! Name resolution of one statement against the state of a script, with the name trace. -/

/-- Resolve the ON table independently of the trigger's home catalog.
Persistent triggers always use their own catalog. -/
def ReadEnvironment.triggerTarget (env : ReadEnvironment) (catalog : Catalog)
    (table : Identifier) (schema : Option Identifier) : Catalog :=
  (env.catalogs.bind fun catalogs =>
    (relationOwner catalogs schema table).bind catalogs.get).getD catalog

/-- Resolve one statement against the state with the name trace, as the resolver run decides it, before
the constraints of the columns are added. BEGIN in an open transaction and
COMMIT or ROLLBACK without one fail when SQLite runs them, not when it prepares
them, so they resolve and leave the error to the execution semantics: such a BEGIN
keeps the first saved catalog, and such a ROLLBACK keeps the current catalog.
A pragma resolves with {name}`resolveStatementPragma`: {lit}`PRAGMA foreign_keys = value` changes the
state's setting outside a transaction and nothing inside one, as SQLite does, and
{lit}`PRAGMA recursive_triggers = value` changes it also inside one. SELECT and supported
writes expand ordinary WITH definitions before their expressions resolve. A statement that is not
SELECT, INSERT, UPDATE or DELETE has no trace. INSERT from a query resolves with
{name}`resolveInsertQueryTraced`. -/
def resolveStatementRun (context : ResolveContext) (state : ResolveState) (statement : Syntax.Statement)
    (env : ReadEnvironment := {}) : Traced NodeRestriction (Resolved.Statement × ResolveState) :=
  match statement with
  | .begin _ => pure (.begin, { state with saved := state.saved.getD state.catalog })
  | .commit => pure (.commit, { state with saved := none })
  | .rollback => pure (.rollback, { state with catalog := state.saved.getD state.catalog, saved := none })
  | .pragma pragma .. => Traced.lift (resolveStatementPragma context state pragma env)
  | .createTable name columns constraints options ifNotExists .. =>
    Traced.lift (state.withCatalog (resolveCreateTableIf context state.catalog name columns constraints options ifNotExists
      (env.name (env.focus.getD .main))))
  | .createView name ifNotExists columns query subqueries .. =>
    Traced.lift (state.withCatalog (resolveCreateView state.catalog name ifNotExists { columns, query, subqueries }
      (env.focus.map env.name)))
  | .createIndex name unique table terms filter ifNotExists .. =>
    Traced.lift (state.withCatalog (resolveCreateIndexIf context state.catalog name unique table terms filter ifNotExists))
  | .addColumn table column .. =>
    Traced.lift (state.withCatalog (resolveAddColumn context state.catalog state.foreignKeys table column
      (env.name (env.focus.getD .main))))
  | .renameTable table newName .. => Traced.lift (state.withCatalog (resolveRenameTable context state.catalog table newName env))
  | .renameColumn table column newName columnToken quoted .. =>
    Traced.lift (state.withCatalog (resolveRenameColumn context state.catalog table column newName columnToken quoted env))
  | .dropColumn table column columnToken .. =>
    Traced.lift (state.withCatalog (resolveDropColumn context state.catalog table column columnToken env))
  | .dropTable name ifExists .. => Traced.lift (state.withWrite context (resolveDropTable state.catalog name ifExists) env)
  | .dropView name ifExists .. => Traced.lift (state.withCatalog (resolveDropView state.catalog name ifExists))
  | .dropIndex name ifExists .. => Traced.lift (state.withCatalog (resolveDropIndex state.catalog name ifExists))
  | .createTrigger name ifNotExists time event table condition body _ _ targetSchema =>
    Traced.lift (state.withCatalog (resolveCreateTrigger state.catalog name ifNotExists
      { table, time, event, condition, body, temporary := env.focus == some .temp, targetSchema }
        (env.triggerTarget state.catalog table targetSchema)))
  | .dropTrigger name ifExists .. => Traced.lift (state.withCatalog (resolveDropTrigger state.catalog name ifExists))
  | .insert table columns rows conflicts algorithm returning subqueries .. =>
    state.withWriteTraced context (resolveCommonTableWriteTraced context state.catalog 6 table (fun _ => [])
      subqueries (fun index nested shapes => resolveInsertTraced context state.catalog table columns
        (rows.map (List.map (Syntax.Expr.reindex index))) conflicts algorithm returning nested shapes none env) env) env
  | .insertSelect table columns body conflicts algorithm returning .. =>
    state.withWriteTraced context
      (resolveInsertQueryTraced context state.catalog table columns body conflicts algorithm returning env) env
  | .update table assignments filter returning subqueries alias .. =>
    state.withWriteTraced context (resolveCommonTableWriteTraced context state.catalog 4 table (fun tableShape => writtenScope table alias none tableShape env)
      subqueries (fun index nested shapes => resolveUpdateTraced context state.catalog table alias
        (assignments.map fun (name, value) => (name, value.reindex index))
        (filter.map (Syntax.Expr.reindex index)) returning nested shapes none env) env) env
  | .select columns source joins filter groupBy orderBy limit offset subqueries having distinct compound =>
    state.withCatalogTraced (resolveSelectTraced context state.catalog
      { columns, source, joins, filter, groupBy, orderBy, limit, offset, parent := none, having, distinct, compound }
      subqueries none env)
  | .delete table filter returning subqueries alias .. =>
    state.withWriteTraced context (resolveCommonTableWriteTraced context state.catalog 3 table (fun tableShape => writtenScope table alias none tableShape env)
      subqueries (fun index nested shapes => resolveDeleteTraced context state.catalog table alias
        (filter.map (Syntax.Expr.reindex index)) returning nested shapes none env) env) env

/-- A single catalog cannot choose a destination for an explicit schema
or a TEMP declaration. Source qualifiers are checked during read resolution. -/
def Syntax.Statement.needsDestination : Syntax.Statement → Bool
  | .createTable _ _ _ _ _ schema temporary => schema.isSome || temporary.isSome
  | .createIndex _ _ _ _ _ _ schema => schema.isSome
  | .renameTable _ _ schema => schema.isSome
  | .renameColumn _ _ _ _ _ schema => schema.isSome
  | .dropColumn _ _ _ schema => schema.isSome
  | .dropTable _ _ schema => schema.isSome
  | .dropView _ _ schema => schema.isSome
  | .dropIndex _ _ schema => schema.isSome
  | .pragma _ schema => schema.isSome
  | .createView _ _ _ _ _ schema temporary => schema.isSome || temporary.isSome
  | .addColumn _ _ schema => schema.isSome
  | .createTrigger _ _ _ _ _ _ _ schema temporary targetSchema => schema.isSome || temporary.isSome || targetSchema.isSome
  | .dropTrigger _ _ schema => schema.isSome
  | .insert _ _ _ _ _ _ _ schema => schema.isSome
  | .insertSelect _ _ _ _ _ _ schema => schema.isSome
  | .update _ _ _ _ _ _ schema => schema.isSome
  | .delete _ _ _ _ _ schema => schema.isSome
  | .select .. | .begin .. | .commit | .rollback => false

/-- Resolve one statement with the same destination check and name diagnostics
as the ordinary resolver. Keep the visits from this run, even on failure.
A statement that needs another schema fails before the first visit. -/
def resolveWithEvidence (context : ResolveContext) (state : ResolveState) (statement : Syntax.Statement) :
    Traced NodeRestriction (Resolved.Statement × ResolveState) :=
  if statement.needsDestination then .error ⟨[], .currentSchema⟩
  else
    let run := resolveStatementRun context state statement
    { run with trace := run.trace.withConstraints state.catalog }

/-- Resolve one statement against the state and give the names that the resolver decided: the result
of {lit}`resolveStatement` and the trace of the run ({name}`resolveStatementRun`) with the
constraints of the columns from the catalog ({name}`NameTrace.withConstraints`). The trace is also given
when the statement fails; then it ends with the failing name and its candidates. The names of stored trigger programs, of DDL bodies and of the
other documented gaps are not in it (see the status file of the task). -/
def resolveStatementTraced (context : ResolveContext) (state : ResolveState) (statement : Syntax.Statement) :
    Except NodeRestriction (Resolved.Statement × ResolveState) × NameTrace :=
  if statement.needsDestination then (.error ⟨[], .currentSchema⟩, [])
  else
    let run := resolveStatementRun context state statement
    (run.drop, run.trace.withConstraints state.catalog)

/-- Resolve one statement against the state, with no statement index: a restriction is one
inside the statement ({name}`NodeRestriction`). It is the result of
{name}`resolveStatementTraced` without the trace, so the two cannot disagree. -/
def resolveStatement (context : ResolveContext) (state : ResolveState) (statement : Syntax.Statement) :
    Except NodeRestriction (Resolved.Statement × ResolveState) :=
  (resolveStatementTraced context state statement).1

/-! Schema preparation records which statement prevented the script from running. -/

/-- Why a schema and a script have no resolution. SQLite refuses to prepare a
schema statement, or the model does not describe a schema or script statement. -/
inductive ScriptIssue where
  /-- The model does not describe this schema statement. -/
  | schemaRestricted (restriction : Restriction)
  /-- SQLite refuses to prepare the schema statement at this zero-based index. -/
  | schemaPrepareError (statement : Nat) (error : PrepareError)
  /-- The model does not describe this script statement. -/
  | scriptRestricted (restriction : Restriction)
  deriving Repr, DecidableEq

/-- Whether a schema statement can describe a catalog: CREATE TABLE, CREATE VIEW, CREATE INDEX or CREATE
TRIGGER. -/
def Syntax.Statement.describesCatalog (statement : Syntax.Statement) : Bool :=
  match statement with
  | .createTable .. | .createView .. | .createIndex .. | .createTrigger .. => !statement.needsDestination
  | .addColumn .. | .renameTable .. | .renameColumn .. | .dropColumn .. | .dropTable .. | .dropView .. | .dropIndex .. | .dropTrigger .. | .begin _ | .commit | .rollback | .insert .. | .insertSelect .. | .update ..
  | .delete .. | .select .. | .pragma .. => false

/-- The first schema statement that cannot describe a catalog, as a restriction. -/
def schemaStatementRestriction (schema : List Syntax.Statement) : Option Restriction :=
  (findPosition (!·.describesCatalog) schema).map fun (index, _) =>
    { statement := index, path := [], kind := .schemaStatement }

/-- The prepare error of a resolved statement, if it is one. -/
def Resolved.Statement.prepareError? : Resolved.Statement → Option PrepareError
  | .prepareError error => some error
  | .createTable .. | .createView .. | .createIndex .. | .createTrigger .. | .addColumn .. | .rewrite _ | .dropColumn .. | .drop .. | .begin
  | .commit | .rollback | .insert .. | .upsert .. | .insertSelect .. | .update .. | .delete .. | .query .. | .setting .. => none

/-- The zero-based index and error of the first prepare error in a list of
resolved statements, from a starting index. -/
def firstPrepareErrorFrom (index : Nat) : List Resolved.Statement → Option (Nat × PrepareError)
  | [] => none
  | statement :: rest => match statement.prepareError? with
    | some error => some (index, error)
    | none => firstPrepareErrorFrom (index + 1) rest

end Belay.Sqlite.Model
