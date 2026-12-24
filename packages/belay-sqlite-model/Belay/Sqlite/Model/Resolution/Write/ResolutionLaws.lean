module

public import Belay.Sqlite.Model.Resolution.Scope.Context
public import Belay.Sqlite.Model.Resolution.Select.CommonTables
public import Belay.Sqlite.Model.Resolution.Select.SelectResolution
public import Belay.Sqlite.Model.Resolution.Select.Subqueries
public import Belay.Sqlite.Model.Resolution.Write.Assignments
public import Belay.Sqlite.Model.Resolution.Write.ForeignKeyPlan
public import Belay.Sqlite.Model.Resolution.Write.InsertQueries
public import Belay.Sqlite.Model.Resolution.Write.RowWrites
public import Belay.Sqlite.Model.Resolution.Write.StableSelfReads
public import Belay.Sqlite.Model.Resolution.Write.TriggerClosure
import Belay.Sqlite.Model.Resolution.Scope.TracedLaws
import Belay.Sqlite.Model.Resolution.Select.QueryAssemblyLaws
import Belay.Sqlite.Model.Resolution.Select.SourceExpansionLaws
import Belay.Sqlite.Model.Resolution.TracedAttr
import all Belay.Sqlite.Model.Resolution.Scope.Context
import all Belay.Sqlite.Model.Resolution.Scope.Traced
import all Belay.Sqlite.Model.Resolution.Select.CommonTables
import all Belay.Sqlite.Model.Resolution.Select.Subqueries
import all Belay.Sqlite.Model.Resolution.Write.Assignments
import all Belay.Sqlite.Model.Resolution.Write.ForeignKeyPlan
import all Belay.Sqlite.Model.Resolution.Write.InsertQueries
import all Belay.Sqlite.Model.Resolution.Write.RowWrites
import all Belay.Sqlite.Model.Resolution.Write.TriggerClosure

public section

set_option doc.verso true

/-! A write with common tables preserves the catalog. -/

namespace Belay.Sqlite.Model

/-- A successful guarded resolution must be the callback's result when rejection
gives a restriction. Proof sketch: the rejected branch cannot give success. -/
theorem successfulWriteOfGuard {condition : Prop} [Decidable condition] {issue : NodeRestriction}
    {write : TracedResolution} {value : Resolved.Statement × Catalog}
    (ok : (if condition then Traced.lift (.error issue) else write).drop = .ok value) :
    write.drop = .ok value := by
  split at ok
  · cases ok
  · exact ok

/-- For every write callback whose successful resolution keeps the catalog for every
query-index mapping, subquery list and shape: every successful resolution through
{name}`resolveCommonTableWrite` keeps the catalog, applying its statement leaves that catalog
unchanged, and its statement is not transaction control.
Proof sketch: expansion errors produce a prepare error or restriction; otherwise the ordinary
write-subquery resolver returns a statement covered by the given catalog fact. -/
theorem resolveCommonTableWrite_same (context : ResolveContext) (catalog after : Catalog) (field : Nat)
    (tableName : Identifier) (scopeOf : CatalogTable → Scope) (subqueries : List Syntax.Subquery)
    (resolveWrite : (Nat → Nat) → List Resolved.Query → SubqueryShapes → StatementResolution)
    (statement : Resolved.Statement)
    (each : ∀ index resolved shapes after statement, resolveWrite index resolved shapes = .ok (statement, after) →
      after = catalog ∧ statement.applyCatalog catalog = catalog ∧ statement.isControl = false)
    {env : ReadEnvironment}
    (ok : resolveCommonTableWrite context catalog field tableName scopeOf subqueries resolveWrite env =
      .ok (statement, after)) :
    after = catalog ∧ statement.applyCatalog catalog = catalog ∧ statement.isControl = false := by
  unfold resolveCommonTableWrite resolveCommonTableWriteTraced resolveViewTargetTraced at ok
  simp only [resolveWriteSubqueriesTraced, traced_drop, prepareError, restrict, issueResolution, Except.mapError] at ok
  repeat' split at ok
  all_goals first
    | (cases ok; exact ⟨rfl, rfl, rfl⟩)
    | (cases ok)
    | (obtain h | ⟨rfl, error, rfl⟩ := resolveViewTarget_cases ok; exact each _ _ _ _ _ h; exact ⟨rfl, rfl, rfl⟩)
    | exact each _ _ _ _ _ ok
  all_goals
    rename_i found
    repeat' split at found
    all_goals try
      replace found := successfulWriteOfGuard found
      repeat' split at found
    all_goals first
      | (cases found; exact ⟨rfl, rfl, rfl⟩)
      | (cases found)
      | (obtain h | ⟨rfl, error, rfl⟩ := resolveViewTarget_cases found; exact each _ _ _ _ _ h; exact ⟨rfl, rfl, rfl⟩)
      | exact each _ _ _ _ _ found

/-! Dropping a write trace preserves both the chosen target and any error. -/

/-- For every stage and continuation: the projection of a stage is the choice on the projection of
the stage, as the write resolvers had it before the trace. Proof sketch: split on the result of the
stage; both sides are equal by definition. -/
@[traced_drop] theorem Traced.drop_stage (catalog : Catalog) (path : List Nat) (step : Traced ValueIssue α)
    (next : α → TracedResolution) :
    (Traced.stage catalog path step next).drop = match step.drop with
      | .error issue => issueResolution catalog path issue
      | .ok value => (next value).drop := by
  unfold Traced.stage
  cases step.drop <;> rfl

/-- For every lookup the projection rejects a write to an existing sequence table,
uses the continuation for another table, and otherwise picks the view or missing case. Proof sketch: split on the lookup; both sides are equal by definition. -/
@[traced_drop] theorem Traced.drop_withTarget (catalog : Catalog) (owner : SchemaId) (table : Identifier) (refusesSystem : Bool)
    (viewCase missingCase : TracedResolution) (found : Nat → CatalogTable → TracedResolution) :
    (Traced.withTarget catalog owner table refusesSystem viewCase missingCase found).drop =
      match catalog.findTable table with
      | some (position, entry) =>
        if table.sameName Catalog.sequenceName then restrict [0] .systemTable else (found position entry).drop
      | none => if (catalog.findView table).isSome then viewCase.drop else missingCase.drop := by
  unfold Traced.withTarget
  dsimp only
  cases catalog.findTable table with
  | some pair => cases pair; by_cases internal : table.sameName Catalog.sequenceName <;> simp [internal, Traced.lift]
  | none => cases (catalog.findView table).isSome <;> rfl

/-! Writes leave the catalog unchanged: a successful resolution of INSERT, UPDATE or
DELETE returns the input catalog, and the resolved statement does not change a catalog
({name}`Belay.Sqlite.Model.Resolved.Statement.applyCatalog`). {lit}`NamesSpec` uses these
lemmas for the unique-names rule, and {lit}`CatalogAgreement` for the catalog that
execution reaches. -/

/-- For every successful resolution of INSERT, the catalog is unchanged and the resolved
statement applied to the input catalog gives the input catalog again
({name}`Resolved.Statement.applyCatalog`); the statement is not transaction control ({name}`Resolved.Statement.isControl`).
Proof sketch: every branch of the resolver returns the input catalog and a write or a
prepare error. -/
theorem resolveInsert_same (context : ResolveContext) (catalog after : Catalog)
    (tableName : Identifier) (names : Option (List Identifier)) (rows : List (List Syntax.Expr))
    (conflicts : List Syntax.ConflictClause) (algorithm : Option ConflictAlgorithm)
    (returning : List Syntax.ResultColumn) (subqueries : List Resolved.Query) (shapes : SubqueryShapes)
    (statement : Resolved.Statement)
    {env : ReadEnvironment}
    (ok : resolveInsert context catalog tableName names rows conflicts algorithm returning subqueries shapes none env =
      .ok (statement, after)) :
    after = catalog ∧ statement.applyCatalog catalog = catalog ∧ statement.isControl = false := by
  unfold resolveInsert resolveInsertTraced at ok
  simp only [traced_drop, prepareError, restrict, issueResolution] at ok
  repeat' split at ok
  all_goals first
    | (cases ok; exact ⟨rfl, rfl, rfl⟩)
    | (cases ok)

/-- For every successful resolution of INSERT from a query, the catalog is unchanged and the resolved
statement is a prepare error, or an INSERT from a query without rules ({name}`Resolved.Statement.insertSelect`).
Proof sketch: every branch of the resolver returns the input catalog with a prepare error, a restriction,
which is not a success, or the INSERT from a query. -/
theorem resolveInsertQuery_form (context : ResolveContext) (catalog after : Catalog)
    (tableName : Identifier) (names : Option (List Identifier)) (body : Syntax.SelectBody)
    (conflicts : List Syntax.ConflictClause) (algorithm : Option ConflictAlgorithm)
    (returning : List Syntax.ResultColumn) (statement : Resolved.Statement)
    {env : ReadEnvironment}
    (ok : (resolveInsertQueryTraced context catalog tableName names body conflicts algorithm returning env).drop =
      .ok (statement, after)) :
    after = catalog ∧ ((∃ error, statement = .prepareError error) ∨
      ∃ table cells query clauses returning algorithm subqueries,
        statement = .insertSelect table cells query clauses returning algorithm subqueries none) := by
  unfold resolveInsertQueryTraced at ok
  simp only [traced_drop, prepareError, restrict, issueResolution] at ok
  repeat' split at ok
  all_goals first
    | (cases ok; exact ⟨rfl, .inl ⟨_, rfl⟩⟩)
    | (cases ok; exact ⟨rfl, .inr ⟨_, _, _, _, _, _, _, rfl⟩⟩)
    | (cases ok)
    | (obtain h | ⟨rfl, error, rfl⟩ := resolveViewTarget_cases
          (show resolveViewTarget context catalog tableName (resolveViewModify catalog tableName) =
            .ok (statement, after) from ok)
       · simp only [resolveViewModify, prepareError] at h
         cases h
         exact ⟨rfl, .inl ⟨_, rfl⟩⟩
       · exact ⟨rfl, .inl ⟨_, rfl⟩⟩)

/-- For every successful resolution of INSERT from a query, the catalog is unchanged and the resolved
statement applied to the input catalog gives the input catalog again; the statement is not transaction
control. Proof sketch: the statement is a prepare error or an INSERT from a query ({name}`resolveInsertQuery_form`), and both leave the catalog. -/
theorem resolveInsertQuery_same (context : ResolveContext) (catalog after : Catalog)
    (tableName : Identifier) (names : Option (List Identifier)) (body : Syntax.SelectBody)
    (conflicts : List Syntax.ConflictClause) (algorithm : Option ConflictAlgorithm)
    (returning : List Syntax.ResultColumn) (statement : Resolved.Statement)
    {env : ReadEnvironment}
    (ok : (resolveInsertQueryTraced context catalog tableName names body conflicts algorithm returning env).drop =
      .ok (statement, after)) :
    after = catalog ∧ statement.applyCatalog catalog = catalog ∧ statement.isControl = false := by
  obtain ⟨rfl, ⟨error, rfl⟩ | ⟨_, _, _, _, _, _, _, rfl⟩⟩ := resolveInsertQuery_form _ _ _ _ _ _ _ _ _ _ ok <;>
    exact ⟨rfl, rfl, rfl⟩

/-- For every successful resolution of UPDATE with or without a target alias,
the catalog is unchanged and the resolved
statement applied to the input catalog gives the input catalog again
({name}`Resolved.Statement.applyCatalog`); the statement is not transaction control ({name}`Resolved.Statement.isControl`).
Proof sketch: every branch of the resolver returns the input catalog and a write or a
prepare error. -/
theorem resolveUpdate_same (context : ResolveContext) (catalog after : Catalog)
    (tableName : Identifier) (alias : Option Identifier) (assignments : List (Identifier × Syntax.Expr))
    (filter : Option Syntax.Expr)
    (returning : List Syntax.ResultColumn) (subqueries : List Resolved.Query) (shapes : SubqueryShapes)
    (statement : Resolved.Statement)
    {env : ReadEnvironment}
    (ok : resolveUpdate context catalog tableName alias assignments filter returning subqueries shapes none env =
      .ok (statement, after)) :
    after = catalog ∧ statement.applyCatalog catalog = catalog ∧ statement.isControl = false := by
  unfold resolveUpdate resolveUpdateTraced at ok
  simp only [traced_drop, prepareError, restrict, issueResolution] at ok
  repeat' split at ok
  all_goals first
    | (cases ok; exact ⟨rfl, rfl, rfl⟩)
    | (cases ok)

/-- For every successful resolution of DELETE with or without a target alias,
the catalog is unchanged and the resolved
statement applied to the input catalog gives the input catalog again
({name}`Resolved.Statement.applyCatalog`); the statement is not transaction control ({name}`Resolved.Statement.isControl`).
Proof sketch: every branch of the resolver returns the input catalog and a write or a
prepare error. -/
theorem resolveDelete_same (context : ResolveContext) (catalog after : Catalog)
    (tableName : Identifier) (alias : Option Identifier) (filter : Option Syntax.Expr) (returning : List Syntax.ResultColumn)
    (subqueries : List Resolved.Query) (shapes : SubqueryShapes) (statement : Resolved.Statement)
    {env : ReadEnvironment}
    (ok : resolveDelete context catalog tableName alias filter returning subqueries shapes none env = .ok (statement, after)) :
    after = catalog ∧ statement.applyCatalog catalog = catalog ∧ statement.isControl = false := by
  unfold resolveDelete resolveDeleteTraced at ok
  simp only [traced_drop, prepareError, restrict, issueResolution] at ok
  repeat' split at ok
  all_goals first
    | (cases ok; exact ⟨rfl, rfl, rfl⟩)
    | (cases ok)

/-! The projection of the traced subquery steps of a write. The steps take a traced callback for
the write itself; their projection is the untraced step with the projection of the callback. -/

/-- For every write step and traced callback: the projection of the traced step over the subqueries of
a write is {name}`resolveWriteSubqueries` with the projection of the callback. Proof sketch: unfold both
sides; the view case and the source stage have the same branches, and the callback is applied to the
same arguments. -/
@[traced_drop] theorem drop_resolveWriteSubqueriesTraced (context : ResolveContext) (catalog : Catalog)
    (field : Nat) (tableName : Identifier) (scopeOf : CatalogTable → Scope) (subqueries : List Syntax.Subquery)
    (resolveWrite : List Resolved.Query → SubqueryShapes → TracedResolution)
    (columnNames : List (Nat × List Identifier)) (viewRoots : List (Nat × Identifier)) (env : ReadEnvironment) :
    (resolveWriteSubqueriesTraced context catalog field tableName scopeOf subqueries resolveWrite columnNames
      viewRoots env).drop =
    resolveWriteSubqueries context catalog field tableName scopeOf subqueries
      (fun resolved shapes => (resolveWrite resolved shapes).drop) columnNames viewRoots env := by
  unfold resolveWriteSubqueries resolveWriteSubqueriesTraced resolveViewTargetTraced
  split
  · simp [traced_drop]
  · simp only [traced_drop]

/-- For every write step with its CTE and view copies and traced callback: the projection of the traced
step is {name}`resolveCommonTableWrite` with the projection of the callback. Proof sketch: unfold both
sides; the view case is the same, and the expansion and the subquery step are equal by
{name}`drop_resolveWriteSubqueriesTraced`, the trace functions leaving the result as it is. -/
@[traced_drop] theorem drop_resolveCommonTableWriteTraced (context : ResolveContext) (catalog : Catalog)
    (field : Nat) (tableName : Identifier) (scopeOf : CatalogTable → Scope) (subqueries : List Syntax.Subquery)
    (resolveWrite : (Nat → Nat) → List Resolved.Query → SubqueryShapes → TracedResolution)
    (env : ReadEnvironment) :
    (resolveCommonTableWriteTraced context catalog field tableName scopeOf subqueries resolveWrite env).drop =
    resolveCommonTableWrite context catalog field tableName scopeOf subqueries
      (fun index resolved shapes => (resolveWrite index resolved shapes).drop) env := by
  unfold resolveCommonTableWrite resolveCommonTableWriteTraced resolveViewTargetTraced
  split
  · simp only [traced_drop]
  · split
    · simp only [traced_drop]
    · simp only [traced_drop]
      split
      · rfl
      · rfl
      · congr 3
        funext resolved shapes
        split <;> rfl

/-- For every write over subqueries: {name}`resolveWriteSubqueries` is a view write
({name}`resolveViewTarget`) for a view target; else it resolves the subqueries around the scope of the
table, checking {name}`stableUpdateRead` on writes that read their own target. Proof sketch: unfold the
traced form and split on the view test and on the result of the subqueries; both sides are equal by
definition. -/
theorem resolveWriteSubqueries_arm (context : ResolveContext) (catalog : Catalog) (field : Nat)
    (tableName : Identifier) (scopeOf : CatalogTable → Scope) (subqueries : List Syntax.Subquery)
    (resolveWrite : List Resolved.Query → SubqueryShapes → StatementResolution)
    (columnNames : List (Nat × List Identifier)) (viewRoots : List (Nat × Identifier)) :
    resolveWriteSubqueries context catalog field tableName scopeOf subqueries resolveWrite columnNames viewRoots =
      if (catalog.findView tableName).isSome then resolveViewTarget context catalog tableName (resolveWrite [] {}) else
      match resolveSubqueries context.profile.dqsDml catalog field
          (QueryScope.ofScope (((catalog.findTable tableName).map
            fun (position, table) => (scopeOf table).withTablePosition position).getD []))
          subqueries columnNames viewRoots with
      | .error (.noSuchTable name) => prepareError catalog (.noSuchTable name)
      | .error (.value issue) => issueResolution catalog [] issue
      | .ok (resolved, shapes) =>
        let written := resolveWrite resolved { later := shapes }
        if (catalog.findTable tableName).any fun (position, table) =>
            resolved.any (·.readsTable position) && !stableUpdateRead catalog tableName
              (((catalog.findTable tableName).map fun (i, t) => (scopeOf t).withTablePosition i).getD [])
              position table written then
          restrict [field] .subqueryReadsTarget
        else written := by
  unfold resolveWriteSubqueries resolveWriteSubqueriesTraced resolveViewTargetTraced
  split
  · simp only [traced_drop]
  · simp only [traced_drop, resolveSubqueries]
    split <;> simp_all

/-- For every write over CTEs and views: {name}`resolveCommonTableWrite` is a view write for a view
target; else, with no copies needed, {name}`resolveWriteSubqueries`; else it expands the definitions and
resolves the write over the copies, with the paths of the issues moved back to the written statement, as
the function did before the name trace. Proof sketch: unfold the traced form and split on the two tests
and on the expansion; the callbacks agree by {name}`drop_resolveWriteSubqueriesTraced`. -/
theorem resolveCommonTableWrite_arm (context : ResolveContext) (catalog : Catalog) (field : Nat)
    (tableName : Identifier) (scopeOf : CatalogTable → Scope) (subqueries : List Syntax.Subquery)
    (resolveWrite : (Nat → Nat) → List Resolved.Query → SubqueryShapes → StatementResolution) :
    resolveCommonTableWrite context catalog field tableName scopeOf subqueries resolveWrite =
      if (catalog.findView tableName).isSome then resolveViewTarget context catalog tableName (resolveWrite id [] {}) else
      if !querySourceCopiesNeeded catalog commonTablePlaceholder subqueries then
        resolveWriteSubqueries context catalog field tableName scopeOf subqueries (resolveWrite id)
      else match expandCommonTables catalog field commonTablePlaceholder subqueries with
        | .error (.noSuchTable name) => prepareError catalog (.noSuchTable name)
        | .error (.value issue) => issueResolution catalog [] issue
        | .ok expanded =>
          let index := fun original => (expanded.rootIndexes.lookup original).getD
            (expanded.copies.queries.size + original)
          (resolveWriteSubqueries context catalog field tableName scopeOf expanded.copies.queries.toList
            (fun resolved shapes => match expanded.copies.recursionIssue field resolved with
              | some issue => issueResolution catalog [] issue
              | none => resolveWrite index resolved shapes) expanded.copies.columnNames
              expanded.copies.viewRoots).mapError fun issue =>
              { issue with path := expanded.copies.originalPath field issue.path } := by
  unfold resolveCommonTableWrite resolveCommonTableWriteTraced resolveViewTargetTraced
  split
  · simp only [traced_drop]
  · split
    · simp only [traced_drop]
    · simp only [traced_drop, expandCommonTables]
      split <;> try simp_all
      all_goals first | rfl | (congr 2; funext resolved shapes; split <;> simp_all [traced_drop])

/-! Attaching trigger and foreign key rules preserves the statement kind and catalog. -/

/-- For every resolved statement and rules, the write with the rules
({name}`Resolved.Statement.withRules`) changes the catalog as the statement does and has its
form. Proof sketch: each constructor keeps every field that the two functions read. -/
theorem Resolved.Statement.withRules_same (statement : Resolved.Statement) (rules : Resolved.WriteRules) :
    (statement.withRules rules).applyCatalog = statement.applyCatalog ∧
      (statement.withRules rules).kind = statement.kind := by
  cases statement <;> exact ⟨rfl, rfl⟩

/-- For every context, state, resolution and result of {name}`ResolveState.withWrite`:
the result is a prepare error with the state unchanged, or comes from a statement of the
resolution with its catalog, with the same catalog change and form, and keeps the saved catalog
and the settings. Proof sketch: unfold the definition; each branch gives a prepare error with the
state, the statement, or the statement with rules, which keeps the catalog change and form
({name}`Resolved.Statement.withRules_same`). -/
theorem ResolveState.withWrite_cases {context : ResolveContext} {state next : ResolveState}
    {result : StatementResolution} {resolved : Resolved.Statement}
    {env : ReadEnvironment}
    (ok : state.withWrite context result env = .ok (resolved, next)) :
    (∃ error, resolved = .prepareError error ∧ next = state) ∨
      ∃ statement catalog, result = .ok (statement, catalog) ∧ next = { state with catalog } ∧
        resolved.applyCatalog = statement.applyCatalog ∧ resolved.kind = statement.kind := by
  unfold ResolveState.withWrite ResolveState.withCatalog at ok
  rcases result with _ | ⟨statement, catalog⟩
  · cases ok
  · simp only [Except.map, bind, Except.bind, pure, Except.pure] at ok
    repeat' split at ok
    all_goals first
      | (cases ok; exact .inl ⟨_, rfl, rfl⟩)
      | (cases ok; exact .inr ⟨_, _, rfl, rfl, (Resolved.Statement.withRules_same _ _).1,
          (Resolved.Statement.withRules_same _ _).2⟩)
      | (cases ok; exact .inr ⟨_, _, rfl, rfl, rfl, rfl⟩)
      | cases ok

end Belay.Sqlite.Model
