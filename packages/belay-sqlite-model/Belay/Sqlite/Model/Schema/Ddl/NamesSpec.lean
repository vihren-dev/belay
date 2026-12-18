import Belay.Sqlite.Model.Resolution.Ddl.StatementPragmaLaws
import Belay.Sqlite.Model.Resolution.Write.WithWriteLaws
import Belay.Sqlite.Model.Resolution.Select.SelectResolutionLaws
import Belay.Sqlite.Model.Resolution.Ddl.ConditionalCreationLaws
import Belay.Sqlite.Model.Resolution.Ddl.SchemaStatementArmsLaws
import Belay.Sqlite.Model.Resolution.Ddl.StatementArmsLaws
import Belay.Sqlite.Model.Schema.Ddl.DropColumnOutcome
import Belay.Sqlite.Model.Schema.Ddl.DropSpec
import Belay.Sqlite.Model.Resolution.Ddl.CreateViewLaws
import Belay.Sqlite.Model.Schema.Ddl.ViewDefinitionSpec
import Belay.Sqlite.Model.Resolution.Write.WriteCatalogLaws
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
  obtain ⟨object, atPosition, _, _⟩ := Catalog.findTable_some _ _ _ _ (by assumption)
  obtain ⟨name, entry⟩ := object
  cases (by assumption : entry = .table _)
  simp only [Catalog.addColumn, atPosition]
  exact .replace _ _ _ atPosition rfl

/-- The resolution state keeps unique names: the current catalog has unique folded
names, and so does the catalog that an open transaction saved, if there is one. -/
def ResolveState.NamesUnique (state : ResolveState) : Prop :=
  state.catalog.NamesUnique ∧ ∀ saved, state.saved = some saved → saved.NamesUnique

/-- Suppose the folded names of tables, views and indexes are jointly unique in the
current catalog and separately in any saved catalog. Trigger names are excluded.
If a statement resolves successfully in any context, the same uniqueness holds
in the resulting current catalog and in any resulting saved catalog.

Proof sketch: transaction control copies or discards catalogs, and pragmas preserve
their names. For other statements, use {name}`CatalogStep` to preserve uniqueness.
A foreign-key prepare error keeps the state by {name}`ResolveState.withWrite_cases`. -/
theorem resolveStatement_namesUnique (context : ResolveContext) (state next : ResolveState)
    (statement : Syntax.Statement) (resolved : Resolved.Statement)
    (unique : state.NamesUnique)
    (ok : resolveStatement context state statement = .ok (resolved, next)) :
    next.NamesUnique := by
  obtain ⟨current, saved⟩ := unique
  have keep : ∀ after, CatalogStep state.catalog after →
      ({ state with catalog := after } : ResolveState).NamesUnique :=
    fun after step => ⟨step.namesUnique current, saved⟩
  have written : ∀ result, state.withWrite context result = .ok (resolved, next) →
      (∀ statement after, result = .ok (statement, after) → CatalogStep state.catalog after) → next.NamesUnique := by
    intro result ok step
    rcases ResolveState.withWrite_cases ok with ⟨_, _, rfl⟩ | ⟨statement, after, rfl, rfl, _, _⟩
    · exact ⟨current, saved⟩
    · exact keep _ (step statement after rfl)
  cases statement with
  | begin =>
    cases ok
    refine ⟨current, fun copy h => ?_⟩
    cases hsaved : state.saved <;> simp [hsaved] at h <;> subst h
    · exact current
    · exact saved _ hsaved
  | commit => cases ok; exact ⟨current, by simp⟩
  | rollback =>
    cases ok
    refine ⟨?_, by simp⟩
    cases hsaved : state.saved
    · simpa [hsaved] using current
    · simpa [hsaved] using saved _ hsaved
  | createTable name columns constraints options ifNotExists =>
    simp only [statement_arms, ResolveState.withCatalog, Except.map] at ok
    split at ok <;> cases ok
    rcases resolveCreateTableIf_cases (by assumption) with ⟨_, kept⟩ | found
    · exact keep _ (kept ▸ .remove _)
    · exact keep _ (resolveCreateTable_step _ _ _ _ _ _ _ _ found)
  | createView name ifNotExists columns query subqueries =>
    simp only [statement_arms, ResolveState.withCatalog, Except.map] at ok
    split at ok <;> cases ok
    exact keep _ (resolveCreateView_step _ _ _ _ _ _ (by assumption))
  | createIndex name unique table terms filter ifNotExists =>
    simp only [statement_arms, ResolveState.withCatalog, Except.map] at ok
    split at ok <;> cases ok
    rcases resolveCreateIndexIf_cases (by assumption) with ⟨_, kept⟩ | found
    · exact keep _ (kept ▸ .remove _)
    · exact keep _ (resolveCreateIndex_step _ _ _ _ _ _ _ _ _ found)
  | addColumn table column =>
    simp only [statement_arms, ResolveState.withCatalog, Except.map] at ok
    split at ok <;> cases ok
    exact keep _ (resolveAddColumn_step _ _ _ _ _ _ _ (by assumption))
  | renameTable table newName =>
    simp only [statement_arms, ResolveState.withCatalog, Except.map] at ok
    split at ok <;> cases ok
    exact keep _ (resolveRenameTable_outcome _ _ _ _ _ _ (by assumption)).step
  | renameColumn table column newName columnToken quoted =>
    simp only [statement_arms, ResolveState.withCatalog, Except.map] at ok
    split at ok <;> cases ok
    exact keep _ (resolveRenameColumn_outcome _ _ _ _ _ _ _ _ _ (by assumption)).step
  | dropColumn table column columnToken =>
    simp only [statement_arms, ResolveState.withCatalog, Except.map] at ok
    split at ok <;> cases ok
    exact keep _ (resolveDropColumn_outcome _ _ _ _ _ _ _ (by assumption)).step
  | dropTable name ifExists =>
    simp only [statement_arms] at ok
    exact written _ ok fun _ _ found => resolveDropTable_step _ _ _ _ _ found
  | dropView name ifExists =>
    simp only [statement_arms, ResolveState.withCatalog, Except.map] at ok
    split at ok <;> cases ok
    exact keep _ (resolveDropView_step _ _ _ _ _ (by assumption))
  | dropIndex name ifExists =>
    simp only [statement_arms, ResolveState.withCatalog, Except.map] at ok
    split at ok <;> cases ok
    exact keep _ (resolveDropIndex_step _ _ _ _ _ (by assumption))
  | createTrigger name ifNotExists time event table condition body =>
    simp only [statement_arms, ResolveState.withCatalog, Except.map] at ok
    split at ok <;> cases ok
    exact keep _ (resolveCreateTrigger_step _ _ _ _ _ _ (by assumption))
  | dropTrigger name ifExists =>
    simp only [statement_arms, ResolveState.withCatalog, Except.map] at ok
    split at ok <;> cases ok
    exact keep _ (resolveDropTrigger_step _ _ _ _ _ (by assumption))
  | insert table columns rows conflicts algorithm returning subqueries =>
    simp only [statement_arms] at ok
    exact written _ ok fun _ _ found => (resolveCommonTableWrite_same _ _ _ _ _ _ _ _ _
      (fun _ _ _ _ _ h => resolveInsert_same _ _ _ _ _ _ _ _ _ _ _ _ h) found).1 ▸ .same
  | insertSelect table columns body conflicts algorithm returning =>
    simp only [statement_arms] at ok
    exact written _ ok fun _ _ found =>
      (resolveInsertQuery_same _ _ _ _ _ _ _ _ _ _ found).1 ▸ .same
  | update table assignments filter returning subqueries =>
    simp only [statement_arms] at ok
    exact written _ ok fun _ _ found => (resolveCommonTableWrite_same _ _ _ _ _ _ _ _ _
      (fun _ _ _ _ _ h => resolveUpdate_same _ _ _ _ _ _ _ _ _ _ h) found).1 ▸ .same
  | delete table filter returning subqueries =>
    simp only [statement_arms] at ok
    exact written _ ok fun _ _ found => (resolveCommonTableWrite_same _ _ _ _ _ _ _ _ _
      (fun _ _ _ _ _ h => resolveDelete_same _ _ _ _ _ _ _ _ _ h) found).1 ▸ .same
  | pragma pragma =>
    rcases resolveStatementPragma_cases ok with ⟨setting, _, _, rfl⟩ | ⟨rfl, _, _⟩
    · cases setting <;> exact ⟨current, saved⟩
    · exact ⟨current, saved⟩
  | select results source joins filter groupBy orderBy limit offset subqueries having distinct =>
    simp only [statement_arms, ResolveState.withCatalog, Except.map] at ok
    split at ok <;> cases ok
    exact keep _ ((resolveSelect_same _ _ _ _ _ _ (by assumption)).1 ▸ .same)

end Belay.Sqlite.Model
