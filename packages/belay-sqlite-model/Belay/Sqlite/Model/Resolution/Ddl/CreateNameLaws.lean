module

public import Belay.Sqlite.Model.Resolution.Ddl.ResolveDefinitions
import all Belay.Sqlite.Model.Resolution.Ddl.ResolveDefinitions
import all Belay.Sqlite.Model.Resolution.Scope.Context
import Belay.Sqlite.Model.Catalog.CatalogStepLaws
public import Belay.Sqlite.Model.Catalog.ParentLookupLaws

public section

set_option doc.verso true

/-! The prepare-error rule ({lit}`lang_createtable.html` R-01232-54838 and the
{lit}`no such table` errors of {lit}`sqlite3LocateTable`): resolution gives a prepare
error that names a catalog object exactly when the named object is missing or the name
is already used. An error names a catalog object when it is not
{lit}`PrepareError.expression`: every other error is an {lit}`ExprError`, which is the
only kind of error that the resolution of expressions and clauses can give. For each
statement, one theorem shows that such an error has its cause, and one shows that the
cause gives the error. -/

namespace Belay.Sqlite.Model

/-- For every CREATE TABLE whose resolution is a prepare error that names a catalog
object, the catalog has an object with the folded name, and the catalog is unchanged. -/
theorem resolveCreateTable_named (context : ResolveContext) (catalog after : Catalog)
    (name : Identifier) (columns : List Syntax.ColumnDefinition) (constraints : List Syntax.TableConstraint)
    (options : Syntax.TableOptions) (error : PrepareError) (named : ∀ cause, error ≠ .expression cause)
    (ok : resolveCreateTable context catalog name columns constraints options = .ok (.prepareError error, after)) :
    (catalog.find name).isSome = true ∧ after = catalog := by
  unfold resolveCreateTable at ok
  simp only [issueResolution, prepareError, restrict] at ok
  repeat' split at ok
  all_goals (try (cases ok; done))
  all_goals cases ok
  all_goals first
    | exact absurd rfl (named _)
    | exact ⟨.inr ⟨_, rfl⟩, rfl⟩
    | (simp_all; done)

/-- For every CREATE TABLE of a name that SQLite does not reserve: when the catalog
has an object with the folded name, the resolution is a prepare error that names a
catalog object, and the catalog is unchanged. -/
theorem resolveCreateTable_used (context : ResolveContext) (catalog : Catalog)
    (name : Identifier) (columns : List Syntax.ColumnDefinition) (constraints : List Syntax.TableConstraint)
    (options : Syntax.TableOptions) (notReserved : reservedName name = false) (used : (catalog.find name).isSome = true) :
    ∃ error, (∀ cause, error ≠ .expression cause) ∧
      resolveCreateTable context catalog name columns constraints options = .ok (.prepareError error, catalog) := by
  unfold resolveCreateTable
  simp only [notReserved, Bool.false_and, Bool.false_eq_true, ite_false, prepareError]
  cases found : catalog.find name with
  | none => simp [found] at used
  | some result =>
    obtain ⟨_, object⟩ := result
    have live := Catalog.find_not_trigger _ _ _ _ found
    cases entry : object.entry <;> cases object <;> simp_all [CatalogObject.isTrigger_eq]

/-- For every CREATE INDEX whose resolution is a prepare error
that names a catalog object: either no table has the folded table name and the error
is {lit}`no such table`, or an object has the folded index name, or the error is
{lit}`views may not be indexed` ({name}`PrepareError.viewNotIndexed`); and the catalog is
unchanged. -/
theorem resolveCreateIndex_named (context : ResolveContext) (catalog after : Catalog)
    (name : Identifier) (unique : Bool) (tableName : Identifier) (terms : List Syntax.OrderTerm)
    (filter : Option Syntax.Expr)
    (error : PrepareError) (named : ∀ cause, error ≠ .expression cause)
    (ok : resolveCreateIndex context catalog name unique tableName terms filter = .ok (.prepareError error, after)) :
    ((catalog.findTable tableName = none ∧ error = .noSuchTable tableName) ∨
      (catalog.find name).isSome = true ∨ error = .viewNotIndexed) ∧ after = catalog := by
  unfold resolveCreateIndex at ok
  simp only [issueResolution, prepareError, restrict] at ok
  repeat' split at ok
  all_goals (try (cases ok; done))
  all_goals cases ok
  all_goals first
    | exact absurd rfl (named _)
    | exact ⟨.inr (.inr rfl), rfl⟩
    | (simp_all; done)

/-- For every CREATE INDEX: when no table or view has the folded table name, the resolution is
{lit}`no such table`, and the catalog is unchanged. -/
theorem resolveCreateIndex_missing (context : ResolveContext) (catalog : Catalog)
    (name : Identifier) (unique : Bool) (tableName : Identifier) (terms : List Syntax.OrderTerm)
    (filter : Option Syntax.Expr)
    (missing : catalog.findTable tableName = none)
    (notView : catalog.findView tableName = none) :
    resolveCreateIndex context catalog name unique tableName terms filter =
      .ok (.prepareError (.noSuchTable tableName), catalog) := by
  unfold resolveCreateIndex
  simp [missing, notView, prepareError]

/-- Suppose {name}`Catalog.findTable` finds the target table, SQLite reserves neither
name, and {name}`Catalog.find` finds a non-trigger object with the folded index name.
Then CREATE INDEX resolves to a prepare error and returns the input catalog unchanged.
For every expression error cause, the returned error differs from the expression error
with that cause. -/
theorem resolveCreateIndex_used (context : ResolveContext) (catalog : Catalog)
    (name : Identifier) (unique : Bool) (tableName : Identifier) (terms : List Syntax.OrderTerm)
    (filter : Option Syntax.Expr)
    (position : Nat) (table : CatalogTable) (found : catalog.findTable tableName = some (position, table))
    (tableAllowed : reservedName tableName = false) (nameAllowed : reservedName name = false)
    (used : (catalog.find name).isSome = true) :
    ∃ error, (∀ cause, error ≠ .expression cause) ∧
      resolveCreateIndex context catalog name unique tableName terms filter = .ok (.prepareError error, catalog) := by
  unfold resolveCreateIndex
  simp only [found, tableAllowed, nameAllowed, Bool.false_eq_true, ite_false, prepareError]
  cases hfind : catalog.find name with
  | none => simp [hfind] at used
  | some result =>
    obtain ⟨_, object⟩ := result
    have live := Catalog.find_not_trigger _ _ _ _ hfind
    cases object with
    | mk objectName entry => cases entry <;> simp_all [CatalogObject.isTrigger_eq]

end Belay.Sqlite.Model
