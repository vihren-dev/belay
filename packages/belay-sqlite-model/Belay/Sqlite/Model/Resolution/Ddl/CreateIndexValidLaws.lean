module

public import Belay.Sqlite.Model.Resolution.Ddl.ResolveDefinitions
import all Belay.Sqlite.Model.Resolution.Ddl.ResolveDefinitions
import all Belay.Sqlite.Model.Resolution.Scope.Context
import Belay.Sqlite.Model.Resolution.Ddl.IndexBoundsLaws
import Belay.Sqlite.Model.Resolution.Scope.SingleScopeLaws
import Belay.Sqlite.Model.Catalog.CatalogLookupLaws
import Belay.Sqlite.Model.Catalog.ParentCoverageLaws
import Belay.Sqlite.Model.Catalog.IndexSupportLaws

public section

set_option doc.verso true

/-! Resolving a CREATE INDEX statement preserves catalog validity. -/

namespace Belay.Sqlite.Model

/-- For every context, valid catalog and successful resolution of CREATE INDEX, the catalog after the
resolution is valid. Proof sketch: split every branch of the resolver. A prepare error returns the
catalog. The branch that appends an index is {name}`Catalog.Valid.createIndex`, with the keys and the
filter below the width of the table ({name}`indexKeys_below`, {name}`indexFilter_below`) and the
keys not empty ({name}`indexKeys_ne_nil`). -/
theorem resolveCreateIndex_valid (context : ResolveContext) (catalog after : Catalog) (name : Identifier)
    (unique : Bool) (tableName : Identifier) (terms : List Syntax.OrderTerm) (filter : Option Syntax.Expr)
    (statement : Resolved.Statement) (valid : catalog.Valid context.profile.limits)
    (ok : resolveCreateIndex context catalog name unique tableName terms filter = .ok (statement, after)) :
    after.Valid context.profile.limits := by
  unfold resolveCreateIndex at ok
  simp only [issueResolution, prepareError, restrict] at ok
  repeat' split at ok
  all_goals first
    | (cases ok; exact valid)
    | (exact absurd (Catalog.find_not_trigger _ _ _ _ (by assumption)) (by simp [CatalogObject.isTrigger_eq]))
    | (cases ok; done)
    | (cases ok
       exact Catalog.Valid.createIndex valid (by assumption) (by simp_all) (by assumption)
         (indexKeys_ne_nil (by assumption)) (indexKeys_below (Scope.single_bounded _ _ _) (by assumption))
         (fun resolved present => indexFilter_below (Scope.single_bounded _ _ _) (by rw [← present]; assumption)))

end Belay.Sqlite.Model
