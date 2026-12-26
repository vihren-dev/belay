module

public import Belay.Sqlite.Model.Catalog.DropKeyLaws
public import Belay.Sqlite.Model.Resolution.Ddl.ColumnChanges
public import Belay.Sqlite.Model.Resolution.Ddl.DefinitionResolution
public import Belay.Sqlite.Model.Resolution.Ddl.Drops
public import Belay.Sqlite.Model.Resolution.Ddl.Pragma
public import Belay.Sqlite.Model.Resolution.Scope.Context
public import Belay.Sqlite.Model.Resolution.Select.DerivedColumns
public import Belay.Sqlite.Model.Resolution.Select.SelectResolution
public import Belay.Sqlite.Model.Resolution.Write.ForeignKeyPlan
public import Belay.Sqlite.Model.Resolution.Write.InsertQueries
public import Belay.Sqlite.Model.Resolution.Write.RowWrites
public import Belay.Sqlite.Model.Resolution.Write.TriggerClosure
public import Belay.Sqlite.Model.Resolution.Write.TriggerDefinitions
import Belay.Sqlite.Model.Catalog.CatalogLookupLaws
import Belay.Sqlite.Model.Catalog.DropShapeLaws
import Belay.Sqlite.Model.Catalog.IndexSupportLaws
import Belay.Sqlite.Model.Resolution.Ddl.AddColumnLaws
import Belay.Sqlite.Model.Resolution.Ddl.DropLaws
import Belay.Sqlite.Model.Resolution.Scope.TracedLaws
import Belay.Sqlite.Model.Resolution.Select.QueryAssemblyLaws
import Belay.Sqlite.Model.Resolution.Select.SourceExpansionLaws
import Belay.Sqlite.Model.Resolution.TracedAttr
import Belay.Sqlite.Model.Resolution.Write.ResolutionLaws
import all Belay.Sqlite.Model.Resolution.Ddl.ColumnChanges
import all Belay.Sqlite.Model.Resolution.Ddl.DefinitionResolution
import all Belay.Sqlite.Model.Resolution.Ddl.Drops
import all Belay.Sqlite.Model.Resolution.Ddl.Pragma
import all Belay.Sqlite.Model.Resolution.Scope.Context
import all Belay.Sqlite.Model.Resolution.Select.SelectResolution
import all Belay.Sqlite.Model.Resolution.Write.Assignments
import all Belay.Sqlite.Model.Resolution.Write.ForeignKeyPlan
import all Belay.Sqlite.Model.Resolution.Write.InsertQueries
import all Belay.Sqlite.Model.Resolution.Write.RowWrites
import all Belay.Sqlite.Model.Resolution.Write.TriggerClosure
import all Belay.Sqlite.Model.Resolution.Write.TriggerDefinitions

public section

set_option doc.verso true

namespace Belay.Sqlite.Model

/-- The facts about the input catalog for each resolved statement.
* CREATE TABLE (with or without a query), VIEW, TRIGGER and INDEX append at the end. An index also refers to a table.
* ADD COLUMN refers to a table and the default fits its strict type ({name}`strictDefaultFits`).
* DROP COLUMN removes a droppable column and stores the catalog with that column removed.
* A rewrite meets the supplied relation between the original and new catalogs.
* DROP removes positions closed under dependencies ({name}`Catalog.DropClosed`).
* Other statements require nothing.

For example, {lean}`(Resolved.Statement.begin).SchemaLinkFor (fun _ _ => True) []` holds. -/
def Resolved.Statement.SchemaLinkFor (rewriteOk : Catalog → Catalog → Prop) (catalog : Catalog) : Resolved.Statement → Prop
  | .createTableAs target .. | .createTable target .. | .createView target .. | .createTrigger target .. => target = catalog.length
  | .createIndex target _ index => target = catalog.length ∧ (catalog.tableAt index.table).isSome = true
  | .addColumn target column _ => (catalog.tableAt target).isSome = true ∧ strictDefaultFits column = true
  | .dropColumn target index stored => catalog.droppable target index = true ∧ stored = catalog.dropColumn target index
  | .drop positions _ => catalog.DropClosed positions
  | .rewrite renamed => rewriteOk catalog renamed
  | .begin | .commit | .rollback | .insert ..
  | .update .. | .upsert .. | .insertSelect .. | .delete .. | .prepareError _ | .query .. | .setting _ _ => True

/-- The selected statement constructor determines which catalog facts are required.
Proof sketch: reduce the predicate for each constructor. -/
theorem Resolved.Statement.schemaLinkFor_iff (rewriteOk : Catalog → Catalog → Prop)
    (catalog : Catalog) (statement : Resolved.Statement) :
    statement.SchemaLinkFor rewriteOk catalog ↔ match statement with
  | .createTableAs target .. | .createTable target .. | .createView target .. | .createTrigger target .. => target = catalog.length
  | .createIndex target _ index => target = catalog.length ∧ (catalog.tableAt index.table).isSome = true
  | .addColumn target column _ => (catalog.tableAt target).isSome = true ∧ strictDefaultFits column = true
  | .dropColumn target index stored => catalog.droppable target index = true ∧ stored = catalog.dropColumn target index
  | .drop positions _ => catalog.DropClosed positions
  | .rewrite renamed => rewriteOk catalog renamed
  | .begin | .commit | .rollback | .insert ..
  | .update .. | .upsert .. | .insertSelect .. | .delete .. | .prepareError _ | .query .. | .setting _ _ => True := by cases statement <;> rfl

variable (rewriteOk : Catalog → Catalog → Prop)

/-- For every successful resolution of CREATE TABLE, the resolved statement meets
{name}`Resolved.Statement.SchemaLinkFor` on the catalog. Proof sketch: every branch of the resolver gives a
prepare error or a CREATE TABLE. -/
theorem resolveCreateTable_schemaLinkFor (context : ResolveContext) (catalog after : Catalog)
    (name : Identifier) (columns : List Syntax.ColumnDefinition) (constraints : List Syntax.TableConstraint)
    (options : Syntax.TableOptions) (statement : Resolved.Statement)
    {owner : Identifier}
    (ok : resolveCreateTable context catalog name columns constraints options owner = .ok (statement, after)) :
    statement.SchemaLinkFor rewriteOk catalog := by
  unfold resolveCreateTable at ok
  simp only [issueResolution, prepareError, restrict] at ok
  repeat' split at ok
  all_goals first | (cases ok; trivial) | (cases ok; exact Catalog.DropClosed.nil _) | (cases ok)

/-- For every successful resolution of CREATE INDEX, the resolved statement meets
{name}`Resolved.Statement.SchemaLinkFor` on the catalog. Proof sketch: every branch of the resolver gives a
prepare error or a CREATE INDEX. -/
theorem resolveCreateIndex_schemaLinkFor (context : ResolveContext) (catalog after : Catalog)
    (name : Identifier) (unique : Bool) (tableName : Identifier) (terms : List Syntax.OrderTerm)
    (filter : Option Syntax.Expr) (statement : Resolved.Statement)
    (ok : resolveCreateIndex context catalog name unique tableName terms filter = .ok (statement, after)) :
    statement.SchemaLinkFor rewriteOk catalog := by
  unfold resolveCreateIndex at ok
  simp only [issueResolution, prepareError, restrict] at ok
  repeat' split at ok
  all_goals first
    | (cases ok; trivial)
    | (cases ok; exact ⟨rfl, by rw [Catalog.tableAt_of_findTable (by assumption)]; rfl⟩)
    | cases ok

/-- For every successful resolution of CREATE TRIGGER, the resolved statement meets
{name}`Resolved.Statement.SchemaLinkFor` on the catalog. Proof sketch: every branch of the resolver gives a
prepare error, a CREATE TRIGGER, or (CREATE TRIGGER IF NOT EXISTS of an existing trigger) a DROP of no object,
which meets the link by {name}`Catalog.DropClosed.nil`. -/
theorem resolveCreateTrigger_schemaLinkFor (catalog after : Catalog) (name : Identifier)
    (ifNotExists : Bool) (trigger : CatalogTrigger) (statement : Resolved.Statement)
    {target : Catalog} (ok : resolveCreateTrigger catalog name ifNotExists trigger target = .ok (statement, after)) :
    statement.SchemaLinkFor rewriteOk catalog := by
  unfold resolveCreateTrigger at ok
  simp only [prepareError] at ok
  repeat' split at ok
  all_goals first | (cases ok; trivial) | (cases ok; exact Catalog.DropClosed.nil _) | (cases ok)

/-- For every successful resolution of INSERT, the resolved statement meets
{name}`Resolved.Statement.SchemaLinkFor` on the catalog. Proof sketch: every branch of the resolver gives a write
or a prepare error. -/
theorem resolveInsert_schemaLinkFor (context : ResolveContext) (catalog after : Catalog)
    (tableName : Identifier) (names : Option (List Identifier)) (rows : List (List Syntax.Expr))
    (conflicts : List Syntax.ConflictClause) (algorithm : Option ConflictAlgorithm)
    (returning : List Syntax.ResultColumn) (subqueries : List Resolved.Query) (shapes : SubqueryShapes)
    (statement : Resolved.Statement)
    {env : ReadEnvironment}
    (ok : resolveInsert context catalog tableName names rows conflicts algorithm returning subqueries shapes none env =
      .ok (statement, after)) : statement.SchemaLinkFor rewriteOk catalog := by
  unfold resolveInsert resolveInsertTraced at ok
  simp only [traced_drop, prepareError, restrict, issueResolution] at ok
  repeat' split at ok
  all_goals first | (cases ok; trivial) | (cases ok; exact Catalog.DropClosed.nil _) | (cases ok)

/-- For every successful resolution of UPDATE with or without a target alias,
the resolved statement meets
{name}`Resolved.Statement.SchemaLinkFor` on the catalog. Proof sketch: every branch of the resolver gives a write
or a prepare error. -/
theorem resolveUpdate_schemaLinkFor (context : ResolveContext) (catalog after : Catalog)
    (tableName : Identifier) (alias : Option Identifier) (assignments : List (Identifier × Syntax.Expr))
    (filter : Option Syntax.Expr)
    (returning : List Syntax.ResultColumn) (subqueries : List Resolved.Query) (shapes : SubqueryShapes)
    (statement : Resolved.Statement)
    {env : ReadEnvironment}
    (ok : resolveUpdate context catalog tableName alias assignments filter returning subqueries shapes none env =
      .ok (statement, after)) : statement.SchemaLinkFor rewriteOk catalog := by
  unfold resolveUpdate resolveUpdateTraced at ok
  simp only [traced_drop, prepareError, restrict, issueResolution] at ok
  repeat' split at ok
  all_goals first | (cases ok; trivial) | (cases ok; exact Catalog.DropClosed.nil _) | (cases ok)

/-- For every successful resolution of DELETE with or without a target alias,
the resolved statement meets
{name}`Resolved.Statement.SchemaLinkFor` on the catalog. Proof sketch: every branch of the resolver gives a write
or a prepare error. -/
theorem resolveDelete_schemaLinkFor (context : ResolveContext) (catalog after : Catalog)
    (tableName : Identifier) (alias : Option Identifier) (filter : Option Syntax.Expr) (returning : List Syntax.ResultColumn)
    (subqueries : List Resolved.Query) (shapes : SubqueryShapes) (statement : Resolved.Statement)
    {env : ReadEnvironment}
    (ok : resolveDelete context catalog tableName alias filter returning subqueries shapes none env = .ok (statement, after)) :
    statement.SchemaLinkFor rewriteOk catalog := by
  unfold resolveDelete resolveDeleteTraced at ok
  simp only [traced_drop, prepareError, restrict, issueResolution] at ok
  repeat' split at ok
  all_goals first | (cases ok; trivial) | (cases ok; exact Catalog.DropClosed.nil _) | (cases ok)

/-- For every successful resolution of a {lit}`SELECT`, the resolved statement meets
{name}`Resolved.Statement.SchemaLinkFor` on the catalog. Proof sketch: every branch of the resolver gives a query
or a prepare error. -/
theorem resolveSelect_schemaLinkFor (context : ResolveContext) (catalog after : Catalog)
    (query : Syntax.Subquery) (subqueries : List Syntax.Subquery) (statement : Resolved.Statement)
    {env : ReadEnvironment}
    (ok : resolveSelect context catalog query subqueries none env = .ok (statement, after)) :
    statement.SchemaLinkFor rewriteOk catalog := by
  unfold resolveSelect resolveSelectTraced at ok
  dsimp only [Traced.drop] at ok
  simp only [prepareError, issueResolution] at ok
  repeat' split at ok
  all_goals first | (cases ok; trivial) | (cases ok; exact Catalog.DropClosed.nil _) | (cases ok)

/-- For every pragma, state and successful resolution of the pragma, the resolved statement meets
{name}`Resolved.Statement.SchemaLinkFor` on the catalog of the state. Proof sketch: by cases on the pragma; each branch
is a setting, a query or a prepare error. -/
theorem resolvePragma_schemaLinkFor {state next : ResolveState} {pragma : Syntax.Pragma}
    {resolved : Resolved.Statement} (ok : resolvePragma state pragma = .ok (resolved, next)) :
    resolved.SchemaLinkFor rewriteOk state.catalog := by
  unfold resolvePragma at ok
  repeat' split at ok
  all_goals first | (cases ok; trivial) | (cases ok; exact Catalog.DropClosed.nil _) | (cases ok)

/-- For every write resolution that meets the schema-link predicate for every copied
query mapping, successful WITH expansion and write resolution also meet that predicate.
Proof sketch: the wrapper's other successful branches are prepare errors; the write branch
has the assumed schema link regardless of its copied queries and explicit column names. -/
theorem resolveCommonTableWrite_schemaLinkFor (context : ResolveContext) (catalog after : Catalog)
    (field : Nat) (tableName : Identifier) (scopeOf : CatalogTable → Scope) (subqueries : List Syntax.Subquery)
    (resolveWrite : (Nat → Nat) → List Resolved.Query → SubqueryShapes → StatementResolution)
    (statement : Resolved.Statement)
    (each : ∀ index resolved shapes after statement, resolveWrite index resolved shapes = .ok (statement, after) →
      statement.SchemaLinkFor rewriteOk catalog)
    {env : ReadEnvironment}
    (ok : resolveCommonTableWrite context catalog field tableName scopeOf subqueries resolveWrite env =
      .ok (statement, after)) : statement.SchemaLinkFor rewriteOk catalog := by
  unfold resolveCommonTableWrite resolveCommonTableWriteTraced resolveViewTargetTraced at ok
  simp only [resolveWriteSubqueriesTraced, traced_drop, prepareError, restrict, issueResolution, Except.mapError] at ok
  repeat' split at ok
  all_goals first
    | (cases ok; trivial)
    | (cases ok; exact Catalog.DropClosed.nil _)
    | (cases ok)
    | (obtain h | ⟨rfl, error, rfl⟩ := resolveViewTarget_cases ok; exact each _ _ _ _ _ h; trivial)
    | exact each _ _ _ _ _ ok
  all_goals
    rename_i found
    repeat' split at found
    all_goals try
      replace found := successfulWriteOfGuard found
      repeat' split at found
    all_goals try simp only [traced_drop] at found
    all_goals first
      | (cases found; trivial)
      | (cases found; exact Catalog.DropClosed.nil _)
      | (cases found)
      | (obtain h | ⟨rfl, error, rfl⟩ := resolveViewTarget_cases found; exact each _ _ _ _ _ h; trivial)
      | exact each _ _ _ _ _ found

/-- Every successful CREATE VIEW resolution meets the statement's schema link.
The fresh view appends at the end. A prepare error requires nothing, and IF NOT EXISTS removes
no positions. Proof sketch: split the resolver and use {name}`Catalog.DropClosed.nil`
for an empty drop. -/
theorem resolveCreateView_schemaLinkFor (catalog after : Catalog) (name : Identifier)
    (ifNotExists : Bool) (view : CatalogView) (statement : Resolved.Statement)
    {owner : Option Identifier}
    (ok : resolveCreateView catalog name ifNotExists view owner = .ok (statement, after)) :
    statement.SchemaLinkFor rewriteOk catalog := by
  unfold resolveCreateView at ok
  simp only [prepareError] at ok
  repeat' split at ok
  all_goals first | (cases ok; trivial) | (cases ok; exact Catalog.DropClosed.nil _) | cases ok

/-- For every successful resolution of ALTER TABLE ADD COLUMN, the resolved statement meets
{name}`Resolved.Statement.SchemaLinkFor` on the catalog. Proof sketch: every branch of the resolver gives a
prepare error, or the ADD COLUMN of a column whose strict default fits
({name}`resolveAddColumn_strictDefaultFits`).
It holds for either value of {lit}`enforced`, which sets only the refusal field of an ADD COLUMN statement. -/
theorem resolveAddColumn_schemaLinkFor (context : ResolveContext) (enforced : Bool) (catalog after : Catalog)
    (tableName : Identifier) (definition : Syntax.ColumnDefinition) (statement : Resolved.Statement)
    {owner : Identifier}
    (ok : resolveAddColumn context catalog enforced tableName definition owner = .ok (statement, after)) :
    statement.SchemaLinkFor rewriteOk catalog := by
  unfold resolveAddColumn at ok
  simp only [prepareError, restrict] at ok
  repeat' split at ok
  all_goals first
    | (cases ok; trivial)
    | (cases ok; done)
    | (simp only [Except.ok.injEq, Prod.mk.injEq] at ok
       obtain ⟨rfl, _⟩ := ok
       refine ⟨?_, ?_⟩
       · rw [Catalog.tableAt_of_findTable (by assumption)]
         rfl
       show strictDefaultFits _ = true
       rw [strictDefaultFits_with]
       simpa using (by assumption : ¬(!strictDefaultFits _) = true))

/-- For every valid catalog and successful resolution of DROP TABLE, the resolved statement meets
{name}`Resolved.Statement.SchemaLinkFor` on the catalog. Proof sketch: a prepare error and a DROP of nothing
meet it trivially or by {name}`Catalog.DropClosed.nil`; the drop of a table meets
{name}`Catalog.DropClosed.table`. -/
theorem resolveDropTable_schemaLinkFor {limits : Limits} {catalog after : Catalog} (name : Identifier)
    (ifExists : Bool) (statement : Resolved.Statement) (valid : catalog.Valid limits)
    (ok : resolveDropTable catalog name ifExists = .ok (statement, after)) : statement.SchemaLinkFor rewriteOk catalog := by
  unfold resolveDropTable at ok
  simp only [prepareError] at ok
  repeat' split at ok
  all_goals first
    | (cases ok; trivial)
    | (cases ok; exact Catalog.DropClosed.nil catalog)
    | (cases ok; exact Catalog.DropClosed.table valid (by assumption))
    | (cases ok; done)

/-- For every valid catalog and successful resolution of DROP INDEX, the resolved statement meets
{name}`Resolved.Statement.SchemaLinkFor` on the catalog. Proof sketch: a prepare error and a DROP of nothing
meet it trivially or by {name}`Catalog.DropClosed.nil`; the drop of an index meets
{name}`Catalog.DropClosed.single`, as the position holds no table. -/
theorem resolveDropIndex_schemaLinkFor {limits : Limits} {catalog after : Catalog} (name : Identifier)
    (ifExists : Bool) (statement : Resolved.Statement) (valid : catalog.Valid limits)
    (ok : resolveDropIndex catalog name ifExists = .ok (statement, after)) : statement.SchemaLinkFor rewriteOk catalog := by
  unfold resolveDropIndex at ok
  simp only [prepareError, restrict] at ok
  repeat' split at ok
  all_goals first
    | (cases ok; trivial)
    | (cases ok; exact Catalog.DropClosed.nil catalog)
    | (cases ok
       obtain ⟨object, index, atPosition, entry⟩ := Catalog.findIndex_some (by assumption)
       exact Catalog.DropClosed.single valid atPosition (by simp [entry]))
    | (cases ok; done)

/-- For every valid catalog and successful resolution of DROP TRIGGER, the resolved statement meets
{name}`Resolved.Statement.SchemaLinkFor` on the catalog. Proof sketch: a prepare error and a DROP of nothing
meet it trivially or by {name}`Catalog.DropClosed.nil`; the drop of a trigger meets
{name}`Catalog.DropClosed.single`, as the position holds no table. -/
theorem resolveDropTrigger_schemaLinkFor {limits : Limits} {catalog after : Catalog} (name : Identifier)
    (ifExists : Bool) (statement : Resolved.Statement) (valid : catalog.Valid limits)
    (ok : resolveDropTrigger catalog name ifExists = .ok (statement, after)) : statement.SchemaLinkFor rewriteOk catalog := by
  unfold resolveDropTrigger at ok
  simp only [prepareError] at ok
  repeat' split at ok
  all_goals first
    | (cases ok; trivial)
    | (cases ok; exact Catalog.DropClosed.nil catalog)
    | (cases ok
       obtain ⟨object, atPosition, entry⟩ := Catalog.findTrigger_some (by assumption)
       exact Catalog.DropClosed.single valid atPosition (by simp [entry]))
    | (cases ok; done)

/-- For every statement, rules and catalog: the write with the rules ({name}`Resolved.Statement.withRules`)
meets {name}`Resolved.Statement.SchemaLinkFor` on the catalog when the statement does. Proof sketch: the rules
change no position of a drop, and no other field that the link reads. -/
theorem Resolved.Statement.schemaLinkFor_withRules {catalog : Catalog} {statement : Resolved.Statement}
    (rules : Resolved.WriteRules) (link : statement.SchemaLinkFor rewriteOk catalog) : (statement.withRules rules).SchemaLinkFor rewriteOk catalog := by
  cases statement <;> exact link

/-- For every context, state, resolution and result of {name}`ResolveState.withWrite`: if every statement
of the resolution meets {name}`Resolved.Statement.SchemaLinkFor` on the catalog of the state, so does the
resolved statement of the result. Proof sketch: unfold the definition; each branch gives a prepare error,
the statement, or the statement with rules ({name}`Resolved.Statement.schemaLinkFor_withRules`). -/
theorem ResolveState.withWrite_schemaLinkFor {context : ResolveContext} {state next : ResolveState}
    {result : StatementResolution} {resolved : Resolved.Statement}
    {env : ReadEnvironment} (ok : state.withWrite context result env = .ok (resolved, next))
    (each : ∀ statement catalog, result = .ok (statement, catalog) → statement.SchemaLinkFor rewriteOk state.catalog) :
    resolved.SchemaLinkFor rewriteOk state.catalog := by
  unfold ResolveState.withWrite ResolveState.withCatalog at ok
  rcases result with _ | ⟨statement, catalog⟩
  · cases ok
  · simp only [Except.map, bind, Except.bind, pure, Except.pure] at ok
    repeat' split at ok
    all_goals first
      | (cases ok; trivial)
      | (cases ok; exact each _ _ rfl)
      | (cases ok; exact Resolved.Statement.schemaLinkFor_withRules rewriteOk _ (each _ _ rfl))
      | cases ok

/-- Every DROP VIEW resolution from a valid catalog meets the resolved
statement's schema link. Proof sketch: errors are trivial; a found view is a
non-table position for {name}`Catalog.DropClosed.single`, and IF EXISTS can drop nothing. -/
theorem resolveDropView_schemaLinkFor {limits : Limits} {catalog after : Catalog} (name : Identifier)
    (ifExists : Bool) (statement : Resolved.Statement) (valid : catalog.Valid limits)
    (ok : resolveDropView catalog name ifExists = .ok (statement, after)) : statement.SchemaLinkFor rewriteOk catalog := by
  unfold resolveDropView at ok
  simp only [prepareError] at ok
  repeat' split at ok
  all_goals first
    | (cases ok; trivial)
    | (cases ok; exact Catalog.DropClosed.nil catalog)
    | (cases ok
       obtain ⟨object, atPosition, entry⟩ := Catalog.findView_some (by assumption)
       exact Catalog.DropClosed.single valid atPosition (by simp [entry]))
    | cases ok

/-- For every context, state and pragma statement that resolves ({name}`resolveStatementPragma`), the
resolved statement meets {name}`Resolved.Statement.SchemaLinkFor` on the catalog of the state. Proof
sketch: a view branch is a query or a prepare error; every other pragma is
{name}`resolvePragma_schemaLinkFor`. -/
theorem resolveStatementPragma_schemaLinkFor {context : ResolveContext} {state next : ResolveState}
    {pragma : Syntax.Pragma} {resolved : Resolved.Statement}
    {env : ReadEnvironment}
    (ok : resolveStatementPragma context state pragma env = .ok (resolved, next)) :
    resolved.SchemaLinkFor rewriteOk state.catalog := by
  unfold resolveStatementPragma at ok
  split at ok
  · rename_i table
    split at ok
    · unfold resolveViewTableInfo at ok
      cases read : viewColumns context state.catalog table env with
      | ok columns =>
        rw [read] at ok
        cases ok
        trivial
      | error issue =>
        rw [read] at ok
        cases issue with
        | noSuchTable name =>
          simp only [readIssueResolution, prepareError, Except.map] at ok
          cases ok
          trivial
        | value inner =>
          cases inner <;> simp only [readIssueResolution, issueResolution, prepareError, restrict, Except.map] at ok
          · cases ok
            trivial
          · cases ok
    · exact resolvePragma_schemaLinkFor rewriteOk ok
  all_goals exact resolvePragma_schemaLinkFor rewriteOk ok

end Belay.Sqlite.Model
