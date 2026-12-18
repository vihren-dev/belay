module

import Belay.Sqlite.Model.Resolution.Scope.TracedLaws
import Belay.Sqlite.Model.Resolution.Scope.TracedListLaws
import Belay.Sqlite.Model.Resolution.Select.SourceStageLaws
import Belay.Sqlite.Model.Resolution.Select.ViewColumnsLaws
import Belay.Sqlite.Model.Resolution.TracedAttr
import all Belay.Sqlite.Model.Resolution.Scope.Context
import all Belay.Sqlite.Model.Resolution.Scope.Traced
import all Belay.Sqlite.Model.Resolution.Write.CommonTableWrites
import all Belay.Sqlite.Model.Resolution.Write.QueryInsert
import all Belay.Sqlite.Model.Resolution.Write.WriteResolution
public import Belay.Sqlite.Model.Resolution.Write.CommonTableWrites
public import Belay.Sqlite.Model.Resolution.Write.QueryInsert

public section

set_option doc.verso true

/-! A common table clause preserves the restriction on query inserts. -/

namespace Belay.Sqlite.Model

/-- For every write resolution whose statements are no INSERT from a query without rules for every copied query
mapping, successful WITH expansion and write resolution also give no INSERT from a query without rules. Proof
sketch: the wrapper's other successful branches are prepare errors; the write branch has the assumed form
regardless of its copied queries and explicit column names. -/
theorem resolveCommonTableWrite_single (context : ResolveContext) (catalog after : Catalog)
    (field : Nat) (tableName : Identifier) (scopeOf : CatalogTable → Scope) (subqueries : List Syntax.Subquery)
    (resolveWrite : (Nat → Nat) → List Resolved.Query → SubqueryShapes → StatementResolution)
    (statement : Resolved.Statement)
    (each : ∀ index resolved shapes after statement, resolveWrite index resolved shapes = .ok (statement, after) →
      statement.fromQuery = false)
    (ok : resolveCommonTableWrite context catalog field tableName scopeOf subqueries resolveWrite =
      .ok (statement, after)) : statement.fromQuery = false := by
  unfold resolveCommonTableWrite resolveCommonTableWriteTraced resolveViewTargetTraced at ok
  simp only [resolveWriteSubqueriesTraced, traced_drop, prepareError, restrict, issueResolution, Except.mapError] at ok
  repeat' split at ok
  all_goals first
    | (cases ok; rfl)
    | (cases ok)
    | (obtain h | ⟨rfl, error, rfl⟩ := resolveViewTarget_cases ok; exact each _ _ _ _ _ h; rfl)
    | exact each _ _ _ _ _ ok
  all_goals
    rename_i found
    repeat' split at found
    all_goals first
      | (cases found; rfl)
      | (cases found)
      | (obtain h | ⟨rfl, error, rfl⟩ := resolveViewTarget_cases found; exact each _ _ _ _ _ h; rfl)
      | exact each _ _ _ _ _ found

end Belay.Sqlite.Model
