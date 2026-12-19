module

public import Belay.Sqlite.Model.Catalog.CatalogLookupLaws
import Belay.Sqlite.Model.Catalog.ParentCoverageLaws
public import Belay.Sqlite.Model.Resolution.Ddl.ResolveDefinitions
public import Belay.Sqlite.Model.Resolution.Ddl.ResolveAddColumn
public import Belay.Sqlite.Model.Resolution.Scope.StatementCatalog
import all Belay.Sqlite.Model.Resolution.Ddl.ResolveDefinitions
import all Belay.Sqlite.Model.Resolution.Ddl.ResolveAddColumn
import all Belay.Sqlite.Model.Resolution.Scope.Context
import all Belay.Sqlite.Model.Resolution.Scope.StatementCatalog

public section

set_option doc.verso true

/-! Catalog effects and statement forms for CREATE and ADD COLUMN. -/

namespace Belay.Sqlite.Model

/-- For every successful resolution of CREATE TABLE, the catalog changes by one
{name}`CatalogStep`: it is unchanged after a prepare error, and otherwise gets one
table whose name {name}`Catalog.find` does not find. Proof sketch: split every branch
of the resolver; each prepare error returns the catalog, and the only branch that
appends is the one where {name}`Catalog.find` found nothing. -/
theorem resolveCreateTable_step (context : ResolveContext) (catalog after : Catalog)
    (name : Identifier) (columns : List Syntax.ColumnDefinition) (constraints : List Syntax.TableConstraint)
    (options : Syntax.TableOptions) (statement : Resolved.Statement)
    (ok : resolveCreateTable context catalog name columns constraints options = .ok (statement, after)) :
    CatalogStep catalog after := by
  unfold resolveCreateTable at ok
  simp only [issueResolution, prepareError, restrict] at ok
  repeat' split at ok
  all_goals first
    | (cases ok; exact .same)
    | (cases ok; exact .createTable _ (by assumption))
    | (exact absurd (Catalog.find_not_trigger _ _ _ _ (by assumption)) (by simp [CatalogObject.isTrigger_eq]))
    | (cases ok)

/-- For every successful resolution of CREATE TABLE, the catalog after it is
{name}`Resolved.Statement.applyCatalog` of the resolved statement, which is not
transaction control. Proof sketch: every branch returns the input catalog with a prepare
error, or the CREATE TABLE at the end of the catalog with {name}`Catalog.createTable`. -/
theorem resolveCreateTable_applyCatalog (context : ResolveContext) (catalog after : Catalog)
    (name : Identifier) (columns : List Syntax.ColumnDefinition) (constraints : List Syntax.TableConstraint)
    (options : Syntax.TableOptions) (statement : Resolved.Statement)
    (ok : resolveCreateTable context catalog name columns constraints options = .ok (statement, after)) :
    after = statement.applyCatalog catalog ∧ statement.isControl = false := by
  unfold resolveCreateTable at ok
  simp only [issueResolution, prepareError, restrict] at ok
  repeat' split at ok
  all_goals first | (cases ok; exact ⟨rfl, rfl⟩) | (cases ok)

/-- For every successful resolution of CREATE INDEX, the catalog changes by one
{name}`CatalogStep`: unchanged after a prepare error, else one appended index whose
name {name}`Catalog.find` does not find. Proof sketch: as for CREATE TABLE, split
every branch; only the branch where the name is unused appends. -/
theorem resolveCreateIndex_step (context : ResolveContext) (catalog after : Catalog)
    (name : Identifier) (unique : Bool) (tableName : Identifier) (terms : List Syntax.OrderTerm)
    (filter : Option Syntax.Expr)
    (statement : Resolved.Statement)
    (ok : resolveCreateIndex context catalog name unique tableName terms filter = .ok (statement, after)) :
    CatalogStep catalog after := by
  unfold resolveCreateIndex at ok
  simp only [issueResolution, prepareError, restrict] at ok
  repeat' split at ok
  all_goals first
    | (cases ok; exact .same)
    | (cases ok; exact .createIndex _ (by assumption))
    | (exact absurd (Catalog.find_not_trigger _ _ _ _ (by assumption)) (by simp [CatalogObject.isTrigger_eq]))
    | (cases ok)

/-- For every successful resolution of CREATE INDEX, the catalog after it is
{name}`Resolved.Statement.applyCatalog` of the resolved statement, which is not
transaction control. Proof sketch: as for CREATE TABLE, with {name}`Catalog.createIndex`.
-/
theorem resolveCreateIndex_applyCatalog (context : ResolveContext) (catalog after : Catalog)
    (name : Identifier) (unique : Bool) (tableName : Identifier) (terms : List Syntax.OrderTerm)
    (filter : Option Syntax.Expr)
    (statement : Resolved.Statement)
    (ok : resolveCreateIndex context catalog name unique tableName terms filter = .ok (statement, after)) :
    after = statement.applyCatalog catalog ∧ statement.isControl = false := by
  unfold resolveCreateIndex at ok
  simp only [issueResolution, prepareError, restrict] at ok
  repeat' split at ok
  all_goals first | (cases ok; exact ⟨rfl, rfl⟩) | (cases ok)

/-- For every successful ADD COLUMN resolution, one {name}`CatalogStep` relates the
input catalog to the output catalog.

Proof sketch: a prepare error keeps the catalog. In the branch that adds the column,
{name}`Catalog.findTable_some` locates the target table. Replacing the table at
that position preserves its name and gives the required step. -/
theorem resolveAddColumn_step (context : ResolveContext) (enforced : Bool) (catalog after : Catalog)
    (tableName : Identifier) (definition : Syntax.ColumnDefinition) (statement : Resolved.Statement)
    (ok : resolveAddColumn context catalog enforced tableName definition = .ok (statement, after)) :
    CatalogStep catalog after := by
  unfold resolveAddColumn at ok
  simp only [prepareError, restrict] at ok
  repeat' split at ok
  all_goals first
    | (cases ok; exact .same)
    | (cases ok; done)
    | cases ok
  exact .addColumn _ (by assumption)

/-- For every successful resolution of ADD COLUMN, the catalog after it is
{name}`Resolved.Statement.applyCatalog` of the resolved statement, which is not
transaction control. Proof sketch: as for CREATE TABLE, with {name}`Catalog.addColumn`.
It holds for either value of {lit}`enforced`, which sets only the refusal field of an ADD COLUMN statement. -/
theorem resolveAddColumn_applyCatalog (context : ResolveContext) (enforced : Bool) (catalog after : Catalog)
    (tableName : Identifier) (definition : Syntax.ColumnDefinition) (statement : Resolved.Statement)
    (ok : resolveAddColumn context catalog enforced tableName definition = .ok (statement, after)) :
    after = statement.applyCatalog catalog ∧ statement.isControl = false := by
  unfold resolveAddColumn at ok
  simp only [prepareError, restrict] at ok
  repeat' split at ok
  all_goals first | (cases ok; exact ⟨rfl, rfl⟩) | (cases ok)

/-- For every context, catalog, name, definitions, constraints, options and resolved statement that
{name}`resolveCreateTable` gives: the statement is a prepare error, or a CREATE TABLE. In plain words,
a CREATE TABLE is refused or it runs. Proof sketch: every branch of the resolver gives a prepare error or
the CREATE TABLE (the branches that end the run give no statement). -/
theorem resolveCreateTable_form (context : ResolveContext) (catalog after : Catalog)
    (name : Identifier) (columns : List Syntax.ColumnDefinition) (constraints : List Syntax.TableConstraint)
    (options : Syntax.TableOptions) (statement : Resolved.Statement)
    (ok : resolveCreateTable context catalog name columns constraints options = .ok (statement, after)) :
    (∃ error, statement = .prepareError error) ∨ ∃ target created table, statement = .createTable target created table := by
  unfold resolveCreateTable at ok
  simp only [issueResolution, prepareError, restrict] at ok
  repeat' split at ok
  all_goals first
    | (cases ok; exact .inr ⟨_, _, _, rfl⟩)
    | (cases ok; exact .inl ⟨_, rfl⟩)
    | (cases ok; done)

end Belay.Sqlite.Model
