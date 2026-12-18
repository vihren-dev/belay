import Belay.Sqlite.Model.Schema.Dispatch.Resolve
import Belay.Sqlite.Model.Catalog.CatalogStepLaws

set_option doc.verso true

/-! CREATE INDEX resolution classifies named prepare errors and gives the error rules for a
missing table and an index name already in use. -/

namespace Belay.Sqlite.Model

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
    | mk objectName entry => cases entry <;> simp_all [CatalogObject.isTrigger, CatalogEntry.isTrigger]

end Belay.Sqlite.Model
