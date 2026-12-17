module

public import Belay.Sqlite.Model.Resolution.Select.ViewColumns
import all Belay.Sqlite.Model.Resolution.Scope.Context
import all Belay.Sqlite.Model.Resolution.Select.ViewColumns

public section

set_option doc.verso true

/-! A failed read of a view during preparation leaves the catalog unchanged. -/

namespace Belay.Sqlite.Model

/-- For every completed write to a view that resolves, either the write itself resolved to that
result, or the result is a prepare error that leaves the catalog as it was (the read of the
view failed). Proof sketch: the completion changes only the one branch of a view-modify error,
and there it gives the same result or the prepare error of a failed read. -/
theorem resolveViewTarget_cases {context : ResolveContext} {catalog after : Catalog} {view : Identifier}
    {written : StatementResolution} {statement : Resolved.Statement}
    (ok : resolveViewTarget context catalog view written = .ok (statement, after)) :
    written = .ok (statement, after) ∨ (after = catalog ∧ ∃ error, statement = .prepareError error) := by
  unfold resolveViewTarget at ok
  split at ok
  · cases ok
  · rename_i written' after'
    split at ok
    · cases read : viewColumns context catalog view with
      | ok columns =>
        rw [read] at ok
        cases ok
        left
        rfl
      | error issue =>
        rw [read] at ok
        right
        cases issue with
        | noSuchTable name =>
          simp only [readIssueResolution, prepareError] at ok
          cases ok
          exact ⟨rfl, _, rfl⟩
        | value inner =>
          cases inner <;> simp only [readIssueResolution, issueResolution, prepareError, restrict] at ok
          · cases ok
            exact ⟨rfl, _, rfl⟩
          · cases ok
    · cases ok
      left
      rfl

end Belay.Sqlite.Model
