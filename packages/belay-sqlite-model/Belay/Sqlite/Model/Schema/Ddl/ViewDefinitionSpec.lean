import Belay.Sqlite.Model.Schema.Ddl.CatalogSpec
import Belay.Sqlite.Model.Shared.Resolved.StatementCatalog
import Belay.Sqlite.Model.Queries.Preparation.ViewDefinitions

set_option doc.verso true

/-! Every successful CREATE VIEW resolution takes one {name}`Belay.Sqlite.Model.CatalogStep`. -/

namespace Belay.Sqlite.Model

/-- For every successful CREATE VIEW resolution, one {name}`CatalogStep` relates the
input catalog to the output catalog.

Proof sketch: a prepare error keeps the catalog. For an existing table or view,
{lit}`IF NOT EXISTS` removes no positions. Fresh creation appends the view. -/
theorem resolveCreateView_step (catalog after : Catalog) (name : Identifier) (ifNotExists : Bool)
    (view : CatalogView) (statement : Resolved.Statement)
    (ok : resolveCreateView catalog name ifNotExists view = .ok (statement, after)) :
    CatalogStep catalog after := by
  unfold resolveCreateView at ok
  simp only [prepareError] at ok
  repeat' split at ok
  all_goals first
    | (cases ok; exact .same)
    | (cases ok; exact .remove _)
    | (cases ok; exact .append _ (by assumption))
    | cases ok

end Belay.Sqlite.Model
