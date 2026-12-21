module

import Belay.Sqlite.Model.Resolution.Scope.TracedLaws
import Belay.Sqlite.Model.Resolution.Scope.TracedListLaws
import Belay.Sqlite.Model.Resolution.Select.SourceStageLaws
import Belay.Sqlite.Model.Resolution.Select.ViewColumnsLaws
import Belay.Sqlite.Model.Resolution.TracedAttr
import all Belay.Sqlite.Model.Resolution.Scope.Context
import all Belay.Sqlite.Model.Resolution.Scope.StatementCatalog
import all Belay.Sqlite.Model.Resolution.Scope.Traced
import all Belay.Sqlite.Model.Resolution.Write.CommonTableWrites
import all Belay.Sqlite.Model.Resolution.Write.WriteResolution
public import Belay.Sqlite.Model.Resolution.Scope.StatementCatalog
public import Belay.Sqlite.Model.Resolution.Write.CommonTableWrites

public section

set_option doc.verso true

/-! A write with common tables preserves the catalog. -/

namespace Belay.Sqlite.Model

/-- For every write callback whose successful resolution keeps the catalog for every
query-index mapping, subquery list and shape: every successful resolution through
{name}`resolveCommonTableWrite` keeps the catalog, applying its statement leaves that catalog
unchanged, and its statement is not transaction control.
Proof sketch: expansion errors produce a prepare error or restriction; otherwise the ordinary
write-subquery resolver returns a statement covered by the given catalog fact. -/
theorem resolveCommonTableWrite_same (context : ResolveContext) (catalog after : Catalog) (field : Nat)
    (tableName : Identifier) (scopeOf : CatalogTable → Scope) (subqueries : List Syntax.Subquery)
    (resolveWrite : (Nat → Nat) → List Resolved.Query → SubqueryShapes → StatementResolution)
    (statement : Resolved.Statement)
    (each : ∀ index resolved shapes after statement, resolveWrite index resolved shapes = .ok (statement, after) →
      after = catalog ∧ statement.applyCatalog catalog = catalog ∧ statement.isControl = false)
    (ok : resolveCommonTableWrite context catalog field tableName scopeOf subqueries resolveWrite =
      .ok (statement, after)) :
    after = catalog ∧ statement.applyCatalog catalog = catalog ∧ statement.isControl = false := by
  unfold resolveCommonTableWrite resolveCommonTableWriteTraced resolveViewTargetTraced at ok
  simp only [resolveWriteSubqueriesTraced, traced_drop, prepareError, restrict, issueResolution, Except.mapError] at ok
  repeat' split at ok
  all_goals first
    | (cases ok; exact ⟨rfl, rfl, rfl⟩)
    | (cases ok)
    | (obtain h | ⟨rfl, error, rfl⟩ := resolveViewTarget_cases ok; exact each _ _ _ _ _ h; exact ⟨rfl, rfl, rfl⟩)
    | exact each _ _ _ _ _ ok
  all_goals
    rename_i found
    repeat' split at found
    all_goals first
      | (cases found; exact ⟨rfl, rfl, rfl⟩)
      | (cases found)
      | (obtain h | ⟨rfl, error, rfl⟩ := resolveViewTarget_cases found; exact each _ _ _ _ _ h; exact ⟨rfl, rfl, rfl⟩)
      | exact each _ _ _ _ _ found

end Belay.Sqlite.Model
