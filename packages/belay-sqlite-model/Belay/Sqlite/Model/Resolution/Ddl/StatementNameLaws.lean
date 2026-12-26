module

public import Belay.Sqlite.Model.Resolution.Ddl.StatementResolve
import Belay.Sqlite.Model.Catalog.CatalogLookupLaws
import Belay.Sqlite.Model.Catalog.CatalogValidityLaws
import Belay.Sqlite.Model.Resolution.Ddl.DdlOutcomeLaws
import Belay.Sqlite.Model.Resolution.Ddl.DefinitionStatementLaws
import Belay.Sqlite.Model.Resolution.Ddl.DropLaws
import Belay.Sqlite.Model.Resolution.Ddl.PragmaLaws
import Belay.Sqlite.Model.Resolution.Ddl.SchemaObjectLaws
import Belay.Sqlite.Model.Resolution.Ddl.StatementArmsLaws
import Belay.Sqlite.Model.Resolution.Ddl.MaterializedResolutionLaws
import Belay.Sqlite.Model.Resolution.Select.SelectStatementLaws
import Belay.Sqlite.Model.Resolution.StatementAttr
import Belay.Sqlite.Model.Resolution.Write.ResolutionLaws
import all Belay.Sqlite.Model.Resolution.Scope.Context

public section

set_option doc.verso true

/-! The unique-names rule for resolution: each statement changes the catalog by one
{name}`Belay.Sqlite.Model.CatalogStep`, so unique folded names stay unique. -/

namespace Belay.Sqlite.Model

/-- A successful rename keeps the catalog or supplies a supported replacement.
Proof sketch: Split on the resolution witness. A prepare error leaves the catalog unchanged and a supported edit gives a rewrite. -/
private theorem RenameResolution.step {context : ResolveContext} {catalog after : Catalog}
    {statement : Resolved.Statement} (result : RenameResolution context catalog after statement) :
    CatalogStep catalog after := by
  rcases result.cases with ⟨rfl, _⟩ | ⟨_, supported, _⟩
  · exact .same
  · exact .rewrite after ((Catalog.supported_iff _ _).mp supported).1

/-- The resolution state keeps unique names: the current catalog has unique folded
names, and so does the catalog that an open transaction saved, if there is one. -/
def ResolveState.NamesUnique (state : ResolveState) : Prop :=
  state.catalog.NamesUnique ∧ ∀ saved, state.saved = some saved → saved.NamesUnique

/-- The initial resolution state has exactly the catalog's unique names.
Proof sketch: the current catalog is unchanged and there is no saved catalog. -/
theorem ResolveState.initial_namesUnique (profile : Profile) {catalog : Catalog}
    (unique : catalog.NamesUnique) : (ResolveState.initial profile catalog).NamesUnique :=
  ⟨unique, by simp [ResolveState.initial]⟩

/-- Name uniqueness in a resolution state includes its current catalog.
Proof sketch: project the current catalog from the invariant. -/
theorem ResolveState.NamesUnique.current {state : ResolveState} (unique : state.NamesUnique) :
    state.catalog.NamesUnique :=
  unique.1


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
  have ok := resolveStatement_local ok
  cases statement with
  | begin =>
    simp only [statement_arms] at ok
    cases ok
    refine ⟨current, fun copy h => ?_⟩
    cases hsaved : state.saved <;> simp [hsaved] at h <;> subst h
    · exact current
    · exact saved _ hsaved
  | commit => simp only [statement_arms] at ok; cases ok; exact ⟨current, by simp⟩
  | rollback =>
    simp only [statement_arms] at ok
    cases ok
    refine ⟨?_, by simp⟩
    cases hsaved : state.saved
    · simpa [hsaved] using current
    · simpa [hsaved] using saved _ hsaved
  | createTableAs =>
    simp only [statement_arms, ResolveState.withCatalog, Except.map] at ok
    split at ok <;> cases ok
    rcases resolveCreateTableAs_cases (by assumption) with ⟨_, _, unchanged⟩ | ⟨_, removed⟩ |
      ⟨table, _, _, _, _, added, fresh, _⟩
    · apply keep; rw [unchanged]; exact .same
    · apply keep; rw [removed]; exact .remove _
    · apply keep; rw [added]; exact .createTableWithSequence table fresh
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
    exact keep _ (resolveRenameTable_resolution _ _ _ _ _ _ (by assumption)).step
  | renameColumn table column newName columnToken quoted =>
    simp only [statement_arms, ResolveState.withCatalog, Except.map] at ok
    split at ok <;> cases ok
    exact keep _ (resolveRenameColumn_resolution _ _ _ _ _ _ _ _ _ (by assumption)).step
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
  | update table assignments filter returning subqueries alias =>
    simp only [statement_arms] at ok
    exact written _ ok fun _ _ found => (resolveCommonTableWrite_same _ _ _ _ _ _ _ _ _
      (fun _ _ _ _ _ h => resolveUpdate_same _ _ _ _ _ _ _ _ _ _ _ h) found).1 ▸ .same
  | delete table filter returning subqueries alias =>
    simp only [statement_arms] at ok
    exact written _ ok fun _ _ found => (resolveCommonTableWrite_same _ _ _ _ _ _ _ _ _
      (fun _ _ _ _ _ h => resolveDelete_same _ _ _ _ _ _ _ _ _ _ h) found).1 ▸ .same
  | pragma pragma =>
    simp only [statement_arms] at ok
    rcases resolveStatementPragma_cases ok with ⟨setting, _, _, rfl⟩ | ⟨rfl, _, _⟩
    · cases setting <;> exact ⟨current, saved⟩
    · exact ⟨current, saved⟩
  | select results source joins filter groupBy orderBy limit offset subqueries having distinct =>
    simp only [statement_arms, ResolveState.withCatalog, Except.map] at ok
    split at ok <;> cases ok
    exact keep _ ((resolveSelect_same _ _ _ _ _ _ (by assumption)).1 ▸ .same)

end Belay.Sqlite.Model
