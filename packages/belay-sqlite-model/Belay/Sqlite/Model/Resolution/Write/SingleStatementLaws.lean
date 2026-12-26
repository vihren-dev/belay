module

public import Belay.Sqlite.Model.Resolution.Ddl.DefinitionResolution
public import Belay.Sqlite.Model.Resolution.Ddl.StatementResolve
public import Belay.Sqlite.Model.Resolution.Write.ForeignKeyPlan
public import Belay.Sqlite.Model.Resolution.Write.InsertQueries
public import Belay.Sqlite.Model.Resolution.Write.RowWrites
public import Belay.Sqlite.Model.Resolution.Write.TriggerClosure
public import Belay.Sqlite.Model.Resolution.Write.TriggerDefinitions
import Belay.Sqlite.Model.Resolution.Ddl.DdlOutcomeLaws
import Belay.Sqlite.Model.Resolution.Ddl.DefinitionStatementLaws
import Belay.Sqlite.Model.Resolution.Ddl.SchemaObjectLaws
import Belay.Sqlite.Model.Resolution.Ddl.StatementArmsLaws
import Belay.Sqlite.Model.Resolution.Scope.TracedLaws
import Belay.Sqlite.Model.Resolution.Select.QueryAssemblyLaws
import Belay.Sqlite.Model.Resolution.Select.SourceExpansionLaws
import Belay.Sqlite.Model.Resolution.StatementAttr
import Belay.Sqlite.Model.Resolution.TracedAttr
import Belay.Sqlite.Model.Resolution.Write.ResolutionLaws
import all Belay.Sqlite.Model.Resolution.Ddl.DdlOutcomeLaws
import all Belay.Sqlite.Model.Resolution.Ddl.DefinitionResolution
import all Belay.Sqlite.Model.Resolution.Scope.Context
import all Belay.Sqlite.Model.Resolution.Scope.Traced
import all Belay.Sqlite.Model.Resolution.Write.Assignments
import all Belay.Sqlite.Model.Resolution.Write.ForeignKeyPlan
import all Belay.Sqlite.Model.Resolution.Write.InsertQueries
import all Belay.Sqlite.Model.Resolution.Write.RowWrites
import all Belay.Sqlite.Model.Resolution.Write.TriggerClosure
import all Belay.Sqlite.Model.Resolution.Write.TriggerDefinitions

public section

set_option doc.verso true

namespace Belay.Sqlite.Model

/-- For every successful resolution of CREATE TABLE, the resolved statement
is neither a {lit}`CREATE TABLE AS SELECT` nor an {lit}`INSERT SELECT` without rules
({name}`Resolved.Statement.fromQuery` is false). Proof sketch: every branch of the resolver gives a prepare error
or a statement of the form of CREATE TABLE. -/
theorem resolveCreateTable_single (context : ResolveContext) (catalog after : Catalog)
    (name : Identifier) (columns : List Syntax.ColumnDefinition) (constraints : List Syntax.TableConstraint)
    (options : Syntax.TableOptions) (statement : Resolved.Statement)
    {owner : Identifier}
    (ok : resolveCreateTable context catalog name columns constraints options owner = .ok (statement, after)) :
    statement.fromQuery = false := by
  unfold resolveCreateTable at ok
  simp only [issueResolution, prepareError, restrict] at ok
  repeat' split at ok
  all_goals first
    | (cases ok; rfl)
    | (cases ok)

/-- For every successful resolution of CREATE INDEX, the resolved statement
is neither a {lit}`CREATE TABLE AS SELECT` nor an {lit}`INSERT SELECT` without rules
({name}`Resolved.Statement.fromQuery` is false). Proof sketch: every branch of the resolver gives a prepare error
or a statement of the form of CREATE INDEX. -/
theorem resolveCreateIndex_single (context : ResolveContext) (catalog after : Catalog)
    (name : Identifier) (unique : Bool) (tableName : Identifier) (terms : List Syntax.OrderTerm)
    (filter : Option Syntax.Expr) (statement : Resolved.Statement)
    (ok : resolveCreateIndex context catalog name unique tableName terms filter = .ok (statement, after)) :
    statement.fromQuery = false := by
  unfold resolveCreateIndex at ok
  simp only [issueResolution, prepareError, restrict] at ok
  repeat' split at ok
  all_goals first
    | (cases ok; rfl)
    | (cases ok)

/-- For every successful resolution of CREATE TRIGGER, the resolved statement
is neither a {lit}`CREATE TABLE AS SELECT` nor an {lit}`INSERT SELECT` without rules
({name}`Resolved.Statement.fromQuery` is false). Proof sketch: every branch of the resolver gives a prepare error
or a statement of the form of CREATE TRIGGER. -/
theorem resolveCreateTrigger_single (catalog after : Catalog) (name : Identifier)
    (ifNotExists : Bool) (trigger : CatalogTrigger) (statement : Resolved.Statement)
    {target : Catalog} (ok : resolveCreateTrigger catalog name ifNotExists trigger target = .ok (statement, after)) :
    statement.fromQuery = false := by
  unfold resolveCreateTrigger at ok
  simp only [prepareError] at ok
  repeat' split at ok
  all_goals first
    | (cases ok; rfl)
    | (cases ok)

/-- For every successful resolution of INSERT, the resolved statement
is neither a {lit}`CREATE TABLE AS SELECT` nor an {lit}`INSERT SELECT` without rules
({name}`Resolved.Statement.fromQuery` is false). Proof sketch: every branch of the resolver gives a prepare error
or a statement of the form of INSERT. -/
theorem resolveInsert_single (context : ResolveContext) (catalog after : Catalog)
    (tableName : Identifier) (names : Option (List Identifier)) (rows : List (List Syntax.Expr))
    (conflicts : List Syntax.ConflictClause) (algorithm : Option ConflictAlgorithm)
    (returning : List Syntax.ResultColumn) (subqueries : List Resolved.Query) (shapes : SubqueryShapes)
    (statement : Resolved.Statement)
    (ok : resolveInsert context catalog tableName names rows conflicts algorithm returning subqueries shapes =
      .ok (statement, after)) : statement.fromQuery = false := by
  unfold resolveInsert resolveInsertTraced at ok
  simp only [traced_drop, prepareError, restrict, issueResolution] at ok
  repeat' split at ok
  all_goals first
    | (cases ok; rfl)
    | (cases ok)

/-- For every successful resolution of UPDATE with or without a target alias,
the resolved statement
is neither a {lit}`CREATE TABLE AS SELECT` nor an {lit}`INSERT SELECT` without rules
({name}`Resolved.Statement.fromQuery` is false). Proof sketch: every branch of the resolver gives a prepare error
or a statement of the form of UPDATE. -/
theorem resolveUpdate_single (context : ResolveContext) (catalog after : Catalog)
    (tableName : Identifier) (alias : Option Identifier) (assignments : List (Identifier × Syntax.Expr))
    (filter : Option Syntax.Expr)
    (returning : List Syntax.ResultColumn) (subqueries : List Resolved.Query) (shapes : SubqueryShapes)
    (statement : Resolved.Statement)
    (ok : resolveUpdate context catalog tableName alias assignments filter returning subqueries shapes =
      .ok (statement, after)) : statement.fromQuery = false := by
  unfold resolveUpdate resolveUpdateTraced at ok
  simp only [traced_drop, prepareError, restrict, issueResolution] at ok
  repeat' split at ok
  all_goals first
    | (cases ok; rfl)
    | (cases ok)

/-- For every successful resolution of DELETE with or without a target alias,
the resolved statement
is neither a {lit}`CREATE TABLE AS SELECT` nor an {lit}`INSERT SELECT` without rules
({name}`Resolved.Statement.fromQuery` is false). Proof sketch: every branch of the resolver gives a prepare error
or a statement of the form of DELETE. -/
theorem resolveDelete_single (context : ResolveContext) (catalog after : Catalog)
    (tableName : Identifier) (alias : Option Identifier) (filter : Option Syntax.Expr) (returning : List Syntax.ResultColumn)
    (subqueries : List Resolved.Query) (shapes : SubqueryShapes) (statement : Resolved.Statement)
    (ok : resolveDelete context catalog tableName alias filter returning subqueries shapes = .ok (statement, after)) :
    statement.fromQuery = false := by
  unfold resolveDelete resolveDeleteTraced at ok
  simp only [traced_drop, prepareError, restrict, issueResolution] at ok
  repeat' split at ok
  all_goals first
    | (cases ok; rfl)
    | (cases ok)

/-! A common table clause preserves the restriction on query consumers. -/

/-- Suppose that, for every copied query mapping, list of resolved queries and set of subquery shapes,
{name}`Resolved.Statement.fromQuery`
is false for every statement returned by the write resolver. It remains false for every
statement returned after WITH expansion and write resolution.
Proof sketch: the wrapper's other successful branches are prepare errors. The write branch has the assumed form
regardless of its copied queries and explicit column names. -/
theorem resolveCommonTableWrite_single (context : ResolveContext) (catalog after : Catalog)
    (field : Nat) (tableName : Identifier) (scopeOf : CatalogTable → Scope) (subqueries : List Syntax.Subquery)
    (resolveWrite : (Nat → Nat) → List Resolved.Query → SubqueryShapes → StatementResolution)
    (statement : Resolved.Statement)
    (each : ∀ index resolved shapes after statement, resolveWrite index resolved shapes = .ok (statement, after) →
      statement.fromQuery = false)
    (ok : resolveCommonTableWrite context catalog field tableName scopeOf subqueries resolveWrite =
      .ok (statement, after)) : statement.fromQuery = false := by
  unfold resolveCommonTableWrite resolveCommonTableWriteTraced resolveViewTargetTraced at ok
  simp only [resolveWriteSubqueriesTraced, traced_drop, prepareError, restrict, issueResolution, Except.mapError] at ok
  repeat' split at ok
  all_goals first
    | (cases ok; rfl)
    | (cases ok)
    | (obtain h | ⟨rfl, error, rfl⟩ := resolveViewTarget_cases ok; exact each _ _ _ _ _ h; rfl)
    | exact each _ _ _ _ _ ok
  all_goals
    rename_i found
    repeat' split at found
    all_goals try
      replace found := successfulWriteOfGuard found
      repeat' split at found
    all_goals first
      | (cases found; rfl)
      | (cases found)
      | (obtain h | ⟨rfl, error, rfl⟩ := resolveViewTarget_cases found; exact each _ _ _ _ _ h; rfl)
      | exact each _ _ _ _ _ found

/-! Only INSERT SELECT and CREATE TABLE AS SELECT can resolve to
statements that consume a query with alternative executions. -/

/-- For every statement for which {name}`Resolved.Statement.fromQuery` is false
and every set of rules, the test remains false after {name}`Resolved.Statement.withRules`.
Proof sketch: adding rules cannot introduce CTAS or an INSERT without rules. -/
theorem Resolved.Statement.fromQuery_withRules {statement : Resolved.Statement} (rules : Resolved.WriteRules)
    (single : statement.fromQuery = false) : (statement.withRules rules).fromQuery = false := by
  cases statement <;> first | exact single | rfl

/-- For every context, state, resolution and result of {name}`ResolveState.withWrite`: if
{name}`Resolved.Statement.fromQuery` is false for every statement of the resolution,
it is also false for the resolved statement of the result. Proof sketch: each branch
gives a prepare error, the statement, or the statement with rules
({name}`Resolved.Statement.fromQuery_withRules`). -/
theorem ResolveState.withWrite_single {context : ResolveContext} {state next : ResolveState}
    {result : StatementResolution} {resolved : Resolved.Statement}
    {env : ReadEnvironment}
    (ok : state.withWrite context result env = .ok (resolved, next))
    (each : ∀ statement catalog, result = .ok (statement, catalog) → statement.fromQuery = false) :
    resolved.fromQuery = false := by
  unfold ResolveState.withWrite ResolveState.withCatalog at ok
  rcases result with _ | ⟨statement, catalog⟩
  · cases ok
  · simp only [Except.map, bind, Except.bind, pure, Except.pure] at ok
    repeat' split at ok
    all_goals first
      | (cases ok; rfl)
      | (cases ok; exact each _ _ rfl)
      | (cases ok; exact Resolved.Statement.fromQuery_withRules _ (each _ _ rfl))
      | cases ok

/-- For every context, initial state and statement, assume the written
statement is neither {lit}`INSERT SELECT` nor {lit}`CREATE TABLE AS SELECT`
({name}`Syntax.Statement.consumesQuery` is false). For every resolved
statement and next state returned by {name}`resolveStatement`, the
resolved statement is neither an {lit}`INSERT SELECT` without rules nor
a {lit}`CREATE TABLE AS SELECT` ({name}`Resolved.Statement.fromQuery` is
false). A restriction requires nothing.
Proof sketch: apply the corresponding resolver lemma in each syntax
case. The key checks preserve the conclusion by
{name}`ResolveState.withWrite_single`. -/
theorem resolveStatement_single (context : ResolveContext) (state next : ResolveState)
    (statement : Syntax.Statement) (resolved : Resolved.Statement) (notQuery : statement.consumesQuery = false)
    (ok : resolveStatement context state statement = .ok (resolved, next)) : resolved.fromQuery = false := by
  have plain : ∀ result, state.withCatalog result = .ok (resolved, next) →
      (∀ statement after, result = .ok (statement, after) → statement.fromQuery = false) →
      resolved.fromQuery = false := by
    intro result ok each
    rcases result with _ | ⟨statement, after⟩
    · cases ok
    · simp only [ResolveState.withCatalog, Except.map, Except.ok.injEq, Prod.mk.injEq] at ok
      obtain ⟨rfl, _⟩ := ok
      exact each _ _ rfl
  have ok := resolveStatement_local ok
  cases statement
  all_goals simp only [statement_arms] at ok
  case begin => cases ok; rfl
  case commit => cases ok; rfl
  case rollback => cases ok; rfl
  case createTable =>
    exact plain _ ok fun _ _ found => by
      rcases resolveCreateTableIf_cases found with ⟨rfl, _⟩ | found
      · rfl
      · exact resolveCreateTable_single _ _ _ _ _ _ _ _ found
  case createView => exact plain _ ok fun _ _ found => resolveCreateView_single _ _ _ _ _ _ found
  case createIndex =>
    exact plain _ ok fun _ _ found => by
      rcases resolveCreateIndexIf_cases found with ⟨rfl, _⟩ | found
      · rfl
      · exact resolveCreateIndex_single _ _ _ _ _ _ _ _ _ found
  case addColumn => exact plain _ ok fun _ _ found => resolveAddColumn_single _ _ _ _ _ _ _ found
  case renameTable =>
    exact plain _ ok fun _ _ found => by
      rcases (resolveRenameTable_resolution _ _ _ _ _ _ found).cases with ⟨_, _, rfl⟩ | ⟨rfl, _⟩ <;> rfl
  case renameColumn =>
    exact plain _ ok fun _ _ found => by
      rcases (resolveRenameColumn_resolution _ _ _ _ _ _ _ _ _ found).cases with ⟨_, _, rfl⟩ | ⟨rfl, _⟩ <;> rfl
  case dropColumn =>
    exact plain _ ok fun _ _ found => by
      rcases resolveDropColumn_outcome _ _ _ _ _ _ _ found with ⟨_, _, rfl⟩ | ⟨_, _, rfl, _⟩ <;> rfl
  case dropTable => exact ResolveState.withWrite_single ok fun _ _ found => resolveDropTable_single _ _ _ found
  case dropView => exact plain _ ok fun _ _ found => resolveDropView_single _ _ _ found
  case dropIndex => exact plain _ ok fun _ _ found => resolveDropIndex_single _ _ _ found
  case createTrigger => exact plain _ ok fun _ _ found => resolveCreateTrigger_single _ _ _ _ _ _ found
  case dropTrigger => exact plain _ ok fun _ _ found => resolveDropTrigger_single _ _ _ found
  case insert =>
    exact ResolveState.withWrite_single ok fun _ _ found => resolveCommonTableWrite_single _ _ _ _ _ _ _ _ _
      (fun _ _ _ _ _ h => resolveInsert_single _ _ _ _ _ _ _ _ _ _ _ _ h) found
  case createTableAs => simp [Syntax.Statement.consumesQuery] at notQuery
  case insertSelect => simp [Syntax.Statement.consumesQuery] at notQuery
  case update =>
    exact ResolveState.withWrite_single ok fun _ _ found => resolveCommonTableWrite_single _ _ _ _ _ _ _ _ _
      (fun _ _ _ _ _ h => resolveUpdate_single _ _ _ _ _ _ _ _ _ _ _ h) found
  case delete =>
    exact ResolveState.withWrite_single ok fun _ _ found => resolveCommonTableWrite_single _ _ _ _ _ _ _ _ _
      (fun _ _ _ _ _ h => resolveDelete_single _ _ _ _ _ _ _ _ _ _ h) found
  case pragma => exact resolveStatementPragma_single ok
  case select => exact plain _ ok fun _ _ found => resolveSelect_single _ _ _ _ _ _ found

end Belay.Sqlite.Model
