import Belay.Sqlite.Model.Schema.Dispatch.Resolve
import Belay.Sqlite.Model.Schema.Ddl.CatalogSpec

set_option doc.verso true

/-! The prepare-error rule for ADD COLUMN and CREATE INDEX, and the transaction rule.
See {lit}`PrepareSpec.lean` for the prepare-error rule. -/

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

end Belay.Sqlite.Model
