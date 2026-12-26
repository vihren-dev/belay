module

public import Belay.Sqlite.Model.Mutation.Ddl.CatalogChanges
public import Belay.Sqlite.Model.Resolution.Ddl.SchemaLinkLaws
public import Belay.Sqlite.Model.Resolution.Exec
public import Belay.Sqlite.Model.Resolution.Scope.TracedLaws
import Belay.Sqlite.Model.Catalog.DropShapeLaws -- shake: keep (Verso references)
import Belay.Sqlite.Model.Resolution.Ddl.AddColumnLaws -- shake: keep (Verso reference)
import Belay.Sqlite.Model.Resolution.Ddl.DropLaws -- shake: keep (Verso reference)
import Belay.Sqlite.Model.Resolution.Scope.StatementControlLaws
import Belay.Sqlite.Model.Resolution.Write.ResolutionLaws
import all Belay.Sqlite.Model.Mutation.Ddl.CatalogChanges

public section

set_option doc.verso true

/-! Facts that the resolver supplies about the input catalog and the resulting statement. -/

namespace Belay.Sqlite.Model

/-- The facts about the input catalog for each resolved statement.
* CREATE TABLE (with or without a query), VIEW, TRIGGER and INDEX append at the end. An index also refers to a table.
* ADD COLUMN refers to a table and the default fits its strict type ({name}`strictDefaultFits`).
* DROP COLUMN removes a droppable column and stores the catalog with that column removed.
* A rewrite preserves the catalog outline ({name}`Catalog.sameOutline`).
* DROP removes positions closed under dependencies ({name}`Catalog.DropClosed`).
* Other statements require nothing.

For example, {lean}`(Resolved.Statement.begin).SchemaLink []` holds. -/
def Resolved.Statement.SchemaLink (catalog : Catalog) : Resolved.Statement → Prop
  | .createTableAs target .. | .createTable target .. | .createView target .. | .createTrigger target .. => target = catalog.length
  | .createIndex target _ index => target = catalog.length ∧ (catalog.tableAt index.table).isSome = true
  | .addColumn target column _ => (catalog.tableAt target).isSome = true ∧ strictDefaultFits column = true
  | .dropColumn target index stored => catalog.droppable target index = true ∧ stored = catalog.dropColumn target index
  | .drop positions _ => catalog.DropClosed positions
  | .rewrite renamed => catalog.sameOutline renamed = true
  | .begin | .commit | .rollback | .insert ..
  | .update .. | .upsert .. | .insertSelect .. | .delete .. | .prepareError _ | .query .. | .setting _ _ => True

/-- The execution-side schema link uses outline equality as the rewrite condition.
Proof sketch: inspect each resolved statement. -/
theorem Resolved.Statement.schemaLink_iff (catalog : Catalog) (statement : Resolved.Statement) :
    statement.SchemaLink catalog ↔
      statement.SchemaLinkFor (fun before after => before.sameOutline after = true) catalog := by
  rw [Resolved.Statement.schemaLinkFor_iff]
  cases statement <;> rfl

/-- For every successful resolution of CREATE TABLE, the resolved statement meets
{name}`Resolved.Statement.SchemaLink` on the catalog. Proof sketch: every branch of the resolver gives a
prepare error or a CREATE TABLE. -/
theorem resolveCreateTable_schemaLink (context : ResolveContext) (catalog after : Catalog)
    (name : Identifier) (columns : List Syntax.ColumnDefinition) (constraints : List Syntax.TableConstraint)
    (options : Syntax.TableOptions) (statement : Resolved.Statement)
    {owner : Identifier}
    (ok : resolveCreateTable context catalog name columns constraints options owner = .ok (statement, after)) :
    statement.SchemaLink catalog := by
  simp only [Resolved.Statement.schemaLink_iff] at ⊢
  exact resolveCreateTable_schemaLinkFor (fun before after => before.sameOutline after = true)
    context catalog after name columns constraints options statement ok

/-- For every successful resolution of CREATE INDEX, the resolved statement meets
{name}`Resolved.Statement.SchemaLink` on the catalog. Proof sketch: every branch of the resolver gives a
prepare error or a CREATE INDEX. -/
theorem resolveCreateIndex_schemaLink (context : ResolveContext) (catalog after : Catalog)
    (name : Identifier) (unique : Bool) (tableName : Identifier) (terms : List Syntax.OrderTerm)
    (filter : Option Syntax.Expr) (statement : Resolved.Statement)
    (ok : resolveCreateIndex context catalog name unique tableName terms filter = .ok (statement, after)) :
    statement.SchemaLink catalog := by
  simp only [Resolved.Statement.schemaLink_iff] at ⊢
  exact resolveCreateIndex_schemaLinkFor (fun before after => before.sameOutline after = true)
    context catalog after name unique tableName terms filter statement ok

/-- For every successful resolution of CREATE TRIGGER, the resolved statement meets
{name}`Resolved.Statement.SchemaLink` on the catalog. Proof sketch: every branch of the resolver gives a
prepare error, a CREATE TRIGGER, or (CREATE TRIGGER IF NOT EXISTS of an existing trigger) a DROP of no object,
which meets the link by {name}`Catalog.DropClosed.nil`. -/
theorem resolveCreateTrigger_schemaLink (catalog after : Catalog) (name : Identifier)
    (ifNotExists : Bool) (trigger : CatalogTrigger) (statement : Resolved.Statement)
    {target : Catalog} (ok : resolveCreateTrigger catalog name ifNotExists trigger target = .ok (statement, after)) :
    statement.SchemaLink catalog := by
  simp only [Resolved.Statement.schemaLink_iff] at ⊢
  exact resolveCreateTrigger_schemaLinkFor (fun before after => before.sameOutline after = true)
    catalog after name ifNotExists trigger statement ok

/-- For every successful resolution of INSERT, the resolved statement meets
{name}`Resolved.Statement.SchemaLink` on the catalog. Proof sketch: every branch of the resolver gives a write
or a prepare error. -/
theorem resolveInsert_schemaLink (context : ResolveContext) (catalog after : Catalog)
    (tableName : Identifier) (names : Option (List Identifier)) (rows : List (List Syntax.Expr))
    (conflicts : List Syntax.ConflictClause) (algorithm : Option ConflictAlgorithm)
    (returning : List Syntax.ResultColumn) (subqueries : List Resolved.Query) (shapes : SubqueryShapes)
    (statement : Resolved.Statement)
    {env : ReadEnvironment}
    (ok : resolveInsert context catalog tableName names rows conflicts algorithm returning subqueries shapes none env =
      .ok (statement, after)) : statement.SchemaLink catalog := by
  simp only [Resolved.Statement.schemaLink_iff] at ⊢
  exact resolveInsert_schemaLinkFor (fun before after => before.sameOutline after = true)
    context catalog after tableName names rows conflicts algorithm returning subqueries shapes statement ok

/-- For every successful resolution of UPDATE with or without a target alias,
the resolved statement meets
{name}`Resolved.Statement.SchemaLink` on the catalog. Proof sketch: every branch of the resolver gives a write
or a prepare error. -/
theorem resolveUpdate_schemaLink (context : ResolveContext) (catalog after : Catalog)
    (tableName : Identifier) (alias : Option Identifier) (assignments : List (Identifier × Syntax.Expr))
    (filter : Option Syntax.Expr)
    (returning : List Syntax.ResultColumn) (subqueries : List Resolved.Query) (shapes : SubqueryShapes)
    (statement : Resolved.Statement)
    {env : ReadEnvironment}
    (ok : resolveUpdate context catalog tableName alias assignments filter returning subqueries shapes none env =
      .ok (statement, after)) : statement.SchemaLink catalog := by
  simp only [Resolved.Statement.schemaLink_iff] at ⊢
  exact resolveUpdate_schemaLinkFor (fun before after => before.sameOutline after = true)
    context catalog after tableName alias assignments filter returning subqueries shapes statement ok

/-- For every successful resolution of DELETE with or without a target alias,
the resolved statement meets
{name}`Resolved.Statement.SchemaLink` on the catalog. Proof sketch: every branch of the resolver gives a write
or a prepare error. -/
theorem resolveDelete_schemaLink (context : ResolveContext) (catalog after : Catalog)
    (tableName : Identifier) (alias : Option Identifier) (filter : Option Syntax.Expr) (returning : List Syntax.ResultColumn)
    (subqueries : List Resolved.Query) (shapes : SubqueryShapes) (statement : Resolved.Statement)
    {env : ReadEnvironment}
    (ok : resolveDelete context catalog tableName alias filter returning subqueries shapes none env = .ok (statement, after)) :
    statement.SchemaLink catalog := by
  simp only [Resolved.Statement.schemaLink_iff] at ⊢
  exact resolveDelete_schemaLinkFor (fun before after => before.sameOutline after = true)
    context catalog after tableName alias filter returning subqueries shapes statement ok

/-- For every successful resolution of a {lit}`SELECT`, the resolved statement meets
{name}`Resolved.Statement.SchemaLink` on the catalog. Proof sketch: every branch of the resolver gives a query
or a prepare error. -/
theorem resolveSelect_schemaLink (context : ResolveContext) (catalog after : Catalog)
    (query : Syntax.Subquery) (subqueries : List Syntax.Subquery) (statement : Resolved.Statement)
    {env : ReadEnvironment}
    (ok : resolveSelect context catalog query subqueries none env = .ok (statement, after)) :
    statement.SchemaLink catalog := by
  simp only [Resolved.Statement.schemaLink_iff] at ⊢
  exact resolveSelect_schemaLinkFor (fun before after => before.sameOutline after = true)
    context catalog after query subqueries statement ok

/-- For every pragma, state and successful resolution of the pragma, the resolved statement meets
{name}`Resolved.Statement.SchemaLink` on the catalog of the state. Proof sketch: by cases on the pragma; each branch
is a setting, a query or a prepare error. -/
theorem resolvePragma_schemaLink {state next : ResolveState} {pragma : Syntax.Pragma}
    {resolved : Resolved.Statement} (ok : resolvePragma state pragma = .ok (resolved, next)) :
    resolved.SchemaLink state.catalog := by
  simp only [Resolved.Statement.schemaLink_iff] at ⊢
  exact resolvePragma_schemaLinkFor (fun before after => before.sameOutline after = true)
    ok

/-- For every write resolution that meets the schema-link predicate for every copied
query mapping, successful WITH expansion and write resolution also meet that predicate.
Proof sketch: the wrapper's other successful branches are prepare errors; the write branch
has the assumed schema link regardless of its copied queries and explicit column names. -/
theorem resolveCommonTableWrite_schemaLink (context : ResolveContext) (catalog after : Catalog)
    (field : Nat) (tableName : Identifier) (scopeOf : CatalogTable → Scope) (subqueries : List Syntax.Subquery)
    (resolveWrite : (Nat → Nat) → List Resolved.Query → SubqueryShapes → StatementResolution)
    (statement : Resolved.Statement)
    (each : ∀ index resolved shapes after statement, resolveWrite index resolved shapes = .ok (statement, after) →
      statement.SchemaLink catalog)
    {env : ReadEnvironment}
    (ok : resolveCommonTableWrite context catalog field tableName scopeOf subqueries resolveWrite env =
      .ok (statement, after)) : statement.SchemaLink catalog := by
  simp only [Resolved.Statement.schemaLink_iff] at each ⊢
  exact resolveCommonTableWrite_schemaLinkFor (fun before after => before.sameOutline after = true)
    context catalog after field tableName scopeOf subqueries resolveWrite statement each ok

/-! Leaf schema-link facts and their transport through write rules.
ADD COLUMN requires a strict default that fits; DROP requires closure of its positions.
Each leaf keeps its own catalog-validity premises. -/

/-- Every successful CREATE VIEW resolution meets the statement's schema link.
The fresh view appends at the end. A prepare error requires nothing, and IF NOT EXISTS removes
no positions. Proof sketch: split the resolver and use {name}`Catalog.DropClosed.nil`
for an empty drop. -/
theorem resolveCreateView_schemaLink (catalog after : Catalog) (name : Identifier)
    (ifNotExists : Bool) (view : CatalogView) (statement : Resolved.Statement)
    {owner : Option Identifier}
    (ok : resolveCreateView catalog name ifNotExists view owner = .ok (statement, after)) :
    statement.SchemaLink catalog := by
  simp only [Resolved.Statement.schemaLink_iff] at ⊢
  exact resolveCreateView_schemaLinkFor (fun before after => before.sameOutline after = true)
    catalog after name ifNotExists view statement ok

/-- For every successful resolution of ALTER TABLE ADD COLUMN, the resolved statement meets
{name}`Resolved.Statement.SchemaLink` on the catalog. Proof sketch: every branch of the resolver gives a
prepare error, or the ADD COLUMN of a column whose strict default fits
({name}`resolveAddColumn_strictDefaultFits`).
It holds for either value of {lit}`enforced`, which sets only the refusal field of an ADD COLUMN statement. -/
theorem resolveAddColumn_schemaLink (context : ResolveContext) (enforced : Bool) (catalog after : Catalog)
    (tableName : Identifier) (definition : Syntax.ColumnDefinition) (statement : Resolved.Statement)
    {owner : Identifier}
    (ok : resolveAddColumn context catalog enforced tableName definition owner = .ok (statement, after)) :
    statement.SchemaLink catalog := by
  simp only [Resolved.Statement.schemaLink_iff] at ⊢
  exact resolveAddColumn_schemaLinkFor (fun before after => before.sameOutline after = true)
    context enforced catalog after tableName definition statement ok

/-- For every valid catalog and successful resolution of DROP TABLE, the resolved statement meets
{name}`Resolved.Statement.SchemaLink` on the catalog. Proof sketch: a prepare error and a DROP of nothing
meet it trivially or by {name}`Catalog.DropClosed.nil`; the drop of a table meets
{name}`Catalog.DropClosed.table`. -/
theorem resolveDropTable_schemaLink {limits : Limits} {catalog after : Catalog} (name : Identifier)
    (ifExists : Bool) (statement : Resolved.Statement) (valid : catalog.Valid limits)
    (ok : resolveDropTable catalog name ifExists = .ok (statement, after)) : statement.SchemaLink catalog := by
  simp only [Resolved.Statement.schemaLink_iff] at ⊢
  exact resolveDropTable_schemaLinkFor (fun before after => before.sameOutline after = true)
    name ifExists statement valid ok

/-- For every valid catalog and successful resolution of DROP INDEX, the resolved statement meets
{name}`Resolved.Statement.SchemaLink` on the catalog. Proof sketch: a prepare error and a DROP of nothing
meet it trivially or by {name}`Catalog.DropClosed.nil`; the drop of an index meets
{name}`Catalog.DropClosed.single`, as the position holds no table. -/
theorem resolveDropIndex_schemaLink {limits : Limits} {catalog after : Catalog} (name : Identifier)
    (ifExists : Bool) (statement : Resolved.Statement) (valid : catalog.Valid limits)
    (ok : resolveDropIndex catalog name ifExists = .ok (statement, after)) : statement.SchemaLink catalog := by
  simp only [Resolved.Statement.schemaLink_iff] at ⊢
  exact resolveDropIndex_schemaLinkFor (fun before after => before.sameOutline after = true)
    name ifExists statement valid ok

/-- For every valid catalog and successful resolution of DROP TRIGGER, the resolved statement meets
{name}`Resolved.Statement.SchemaLink` on the catalog. Proof sketch: a prepare error and a DROP of nothing
meet it trivially or by {name}`Catalog.DropClosed.nil`; the drop of a trigger meets
{name}`Catalog.DropClosed.single`, as the position holds no table. -/
theorem resolveDropTrigger_schemaLink {limits : Limits} {catalog after : Catalog} (name : Identifier)
    (ifExists : Bool) (statement : Resolved.Statement) (valid : catalog.Valid limits)
    (ok : resolveDropTrigger catalog name ifExists = .ok (statement, after)) : statement.SchemaLink catalog := by
  simp only [Resolved.Statement.schemaLink_iff] at ⊢
  exact resolveDropTrigger_schemaLinkFor (fun before after => before.sameOutline after = true)
    name ifExists statement valid ok

/-- For every statement, rules and catalog: the write with the rules ({name}`Resolved.Statement.withRules`)
meets {name}`Resolved.Statement.SchemaLink` on the catalog when the statement does. Proof sketch: the rules
change no position of a drop, and no other field that the link reads. -/
theorem Resolved.Statement.schemaLink_withRules {catalog : Catalog} {statement : Resolved.Statement}
    (rules : Resolved.WriteRules) (link : statement.SchemaLink catalog) : (statement.withRules rules).SchemaLink catalog := by
  simp only [Resolved.Statement.schemaLink_iff] at link ⊢
  exact Resolved.Statement.schemaLinkFor_withRules (fun before after => before.sameOutline after = true)
    rules link

/-- For every context, state, resolution and result of {name}`ResolveState.withWrite`: if every statement
of the resolution meets {name}`Resolved.Statement.SchemaLink` on the catalog of the state, so does the
resolved statement of the result. Proof sketch: unfold the definition; each branch gives a prepare error,
the statement, or the statement with rules ({name}`Resolved.Statement.schemaLink_withRules`). -/
theorem ResolveState.withWrite_schemaLink {context : ResolveContext} {state next : ResolveState}
    {result : StatementResolution} {resolved : Resolved.Statement}
    {env : ReadEnvironment} (ok : state.withWrite context result env = .ok (resolved, next))
    (each : ∀ statement catalog, result = .ok (statement, catalog) → statement.SchemaLink state.catalog) :
    resolved.SchemaLink state.catalog := by
  simp only [Resolved.Statement.schemaLink_iff] at each ⊢
  exact ResolveState.withWrite_schemaLinkFor (fun before after => before.sameOutline after = true)
    ok each

/-- Every DROP VIEW resolution from a valid catalog meets the resolved
statement's schema link. Proof sketch: errors are trivial; a found view is a
non-table position for {name}`Catalog.DropClosed.single`, and IF EXISTS can drop nothing. -/
theorem resolveDropView_schemaLink {limits : Limits} {catalog after : Catalog} (name : Identifier)
    (ifExists : Bool) (statement : Resolved.Statement) (valid : catalog.Valid limits)
    (ok : resolveDropView catalog name ifExists = .ok (statement, after)) : statement.SchemaLink catalog := by
  simp only [Resolved.Statement.schemaLink_iff] at ⊢
  exact resolveDropView_schemaLinkFor (fun before after => before.sameOutline after = true)
    name ifExists statement valid ok

/-! The link of a resolved PRAGMA statement to its catalog (ADR 0022, D3, slice 4). A
{lit}`PRAGMA table_info` of a view reads the columns of the view
({lit}`viewColumns`), so its proof has a case for each result of that read. -/

/-- For every context, state and pragma statement that resolves ({name}`resolveStatementPragma`), the
resolved statement meets {name}`Resolved.Statement.SchemaLink` on the catalog of the state. Proof
sketch: a view branch is a query or a prepare error; every other pragma is
{name}`resolvePragma_schemaLink`. -/
theorem resolveStatementPragma_schemaLink {context : ResolveContext} {state next : ResolveState}
    {pragma : Syntax.Pragma} {resolved : Resolved.Statement}
    {env : ReadEnvironment}
    (ok : resolveStatementPragma context state pragma env = .ok (resolved, next)) :
    resolved.SchemaLink state.catalog := by
  simp only [Resolved.Statement.schemaLink_iff] at ⊢
  exact resolveStatementPragma_schemaLinkFor (fun before after => before.sameOutline after = true)
    ok

/-- Facts about a successful {name}`resolveStatement` resolution. The state equation is unconditional.
The schema link requires a valid current catalog, at any limits. Validity of
the next state requires execution mode and validity of both starting catalogs.
For example, {lean}`Resolved.Statement.rollback` restores the saved catalog.
Use the individual fields when only one guarantee is needed. -/
structure ResolverCertificate (context : ResolveContext) (state : ResolveState)
    (resolved : Resolved.Statement) (next : ResolveState) : Prop where
  /-- {name}`ResolveState.after` determines the full next resolver state. -/
  after : next = state.after resolved
  /-- For any limits, {name}`Catalog.Valid` of the current catalog supplies {name}`Resolved.Statement.SchemaLink`. -/
  link : ∀ limits, state.catalog.Valid limits → resolved.SchemaLink state.catalog
  /-- Execution mode and {name}`ResolveState.Valid` of the input imply validity of the next state. -/
  valid : context.mode = .execution → state.Valid context.profile.limits →
    next.Valid context.profile.limits

/-- Facts supplied by an ordinary catalog resolver. It returns a non-control
statement and its catalog change. For a statement already attached to a state,
use {name}`ResolverCertificate`.
The link and validity facts retain their
different premises; validity alone requires execution mode. -/
structure CatalogCertificate (context : ResolveContext) (catalog : Catalog)
    (resolved : Resolved.Statement) (next : Catalog) : Prop where
  /-- The returned catalog equals {name}`Resolved.Statement.applyCatalog` on the input. -/
  after : next = resolved.applyCatalog catalog
  /-- {name}`Resolved.Statement.isControl` is false for this statement. -/
  ordinary : resolved.isControl = false
  /-- For any limits, {name}`Catalog.Valid` of the input supplies {name}`Resolved.Statement.SchemaLink`. -/
  link : ∀ limits, catalog.Valid limits → resolved.SchemaLink catalog
  /-- Execution mode and {name}`Catalog.Valid` at the context limits imply validity of the next catalog. -/
  valid : context.mode = .execution → catalog.Valid context.profile.limits →
    next.Valid context.profile.limits

/-- For each successful {name}`ResolveState.withCatalog` result, certificates for
its underlying catalog result give a {name}`ResolverCertificate` and keep the saved catalog. Proof sketch: a successful map has one underlying catalog result;
its non-control equation identifies the complete next state. -/
theorem certificate_withCatalog {context : ResolveContext} {state next : ResolveState}
    {resolved : Resolved.Statement} {result : StatementResolution}
    (ok : state.withCatalog result = .ok (resolved, next))
    (each : ∀ statement after, result = .ok (statement, after) →
      CatalogCertificate context state.catalog statement after) :
    ResolverCertificate context state resolved next := by
  obtain ⟨after, found, rfl⟩ := ResolveState.withCatalog_ok ok
  have facts := each _ _ found
  refine ⟨?_, facts.link, fun execution valid => ?_⟩
  · rw [state.after_of_isControl facts.ordinary, facts.after]
  · rw [ResolveState.valid_iff] at valid ⊢
    exact ⟨facts.valid execution valid.1, valid.2⟩

/-- For each successful {name}`ResolveState.withWrite` result, certificates for
its underlying catalog result give a {name}`ResolverCertificate`, including rule wrapping
and prepare errors. Proof sketch: its existing case law exposes an unchanged error
state or an attached catalog. Rule wrapping keeps the catalog action and kind;
the schema-link transport accounts for the rules separately. -/
theorem certificate_withWrite {context : ResolveContext} {state next : ResolveState}
    {resolved : Resolved.Statement} {result : StatementResolution}
    {env : ReadEnvironment} (ok : state.withWrite context result env = .ok (resolved, next))
    (each : ∀ statement after, result = .ok (statement, after) →
      CatalogCertificate context state.catalog statement after) :
    ResolverCertificate context state resolved next := by
  have link : ∀ limits, state.catalog.Valid limits → resolved.SchemaLink state.catalog :=
    fun limits valid => ResolveState.withWrite_schemaLink ok
      (fun statement after found => (each statement after found).link limits valid)
  rcases ResolveState.withWrite_cases ok with
    ⟨error, rfl, rfl⟩ | ⟨statement, after, found, rfl, catalog, kind⟩
  · exact ⟨by rw [ResolveState.after_prepareError], link, fun _ valid => valid⟩
  · have facts := each statement after found
    have ordinary : resolved.isControl = false := by
      exact (Resolved.Statement.isControl_of_kind kind).trans facts.ordinary
    refine ⟨?_, link, fun execution valid => ?_⟩
    · rw [state.after_of_isControl ordinary, catalog, facts.after]
    · rw [ResolveState.valid_iff] at valid ⊢
      exact ⟨facts.valid execution valid.1, valid.2⟩

/-! {name}`ResolverCertificate` separates the assumptions of state equality,
schema linkage and validity. {name}`certificate_withCatalog` and
{name}`certificate_withWrite` transport these facts through the shared resolver
state attachments, so each syntax arm supplies only its leaf facts. -/

/-- BEGIN saves a valid catalog. Proof sketch: split on the previous snapshot. -/
theorem ResolverCertificate.begin (context : ResolveContext) (state : ResolveState) :
    ResolverCertificate context state .begin
      { state with saved := state.saved.getD state.catalog } := by
  refine ⟨(state.after_begin).symm, fun _ _ => trivial, fun _ valid => ?_⟩
  rw [ResolveState.valid_iff] at valid ⊢
  refine ⟨valid.1, ?_⟩
  intro copy h
  cases hsaved : state.saved <;> simp [hsaved] at h <;> subst h
  · exact valid.1
  · exact valid.2 _ hsaved

/-- COMMIT keeps the current catalog. Proof sketch: the saved catalog is empty. -/
theorem ResolverCertificate.commit (context : ResolveContext) (state : ResolveState) :
    ResolverCertificate context state .commit
      { state with saved := none } := by
  exact ⟨(state.after_commit).symm, fun _ _ => trivial, fun _ valid => by
    rw [ResolveState.valid_iff] at valid ⊢
    refine ⟨valid.1, by simp⟩⟩

/-- ROLLBACK restores a valid catalog. Proof sketch: split on the saved catalog. -/
theorem ResolverCertificate.rollback (context : ResolveContext) (state : ResolveState) :
    ResolverCertificate context state .rollback
      { state with catalog := state.saved.getD state.catalog, saved := none } := by
  refine ⟨(state.after_rollback).symm, fun _ _ => trivial, fun _ valid => ?_⟩
  rw [ResolveState.valid_iff] at valid ⊢
  refine ⟨?_, by simp⟩
  cases hsaved : state.saved
  · simpa [hsaved] using valid.1
  · simpa [hsaved] using valid.2 _ hsaved

end Belay.Sqlite.Model
