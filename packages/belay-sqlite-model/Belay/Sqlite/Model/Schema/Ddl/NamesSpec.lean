import Belay.Sqlite.Model.Schema.Ddl.StatementArms
import Belay.Sqlite.Model.Schema.Dispatch.StatementArms
import Belay.Sqlite.Model.Schema.Ddl.DropColumnOutcome
import Belay.Sqlite.Model.Schema.Ddl.DropSpec
import Belay.Sqlite.Model.Queries.Preparation.ViewDefinitionSpec
import Belay.Sqlite.Model.Queries.Preparation.WriteCatalogSpec
import Belay.Sqlite.Model.Schema.Writes.WriteCatalogSpec
import Belay.Sqlite.Model.Schema.Triggers.TriggerDefinitionSpec

set_option doc.verso true

/-! The unique-names rule for resolution: each statement changes the catalog by one
{name}`Belay.Sqlite.Model.CatalogStep`, so unique folded names stay unique. -/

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
    | (cases ok; exact .append _ (by assumption))
    | (exact absurd (Catalog.find_not_trigger _ _ _ _ (by assumption)) (by simp [CatalogObject.isTrigger,
        CatalogEntry.isTrigger]))
    | (cases ok)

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
    | (cases ok; exact .append _ (by assumption))
    | (exact absurd (Catalog.find_not_trigger _ _ _ _ (by assumption)) (by simp [CatalogObject.isTrigger,
        CatalogEntry.isTrigger]))
    | (cases ok)

/-- The resolution state keeps unique names: the current catalog has unique folded
names, and so does the catalog that an open transaction saved, if there is one. -/
def ResolveState.NamesUnique (state : ResolveState) : Prop :=
  state.catalog.NamesUnique ∧ ∀ saved, state.saved = some saved → saved.NamesUnique

end Belay.Sqlite.Model
