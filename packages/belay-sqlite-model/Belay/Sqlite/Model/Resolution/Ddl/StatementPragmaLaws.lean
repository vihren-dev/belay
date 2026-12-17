module

import Belay.Sqlite.Model.Resolution.Ddl.PragmaResolutionLaws
import all Belay.Sqlite.Model.Resolution.Ddl.StatementPragma
import all Belay.Sqlite.Model.Resolution.Ddl.ViewTableInfo
import all Belay.Sqlite.Model.Resolution.Scope.Context
import all Belay.Sqlite.Model.Resolution.Scope.StatementCatalog
import all Belay.Sqlite.Model.Resolution.Select.ViewColumns
public import Belay.Sqlite.Model.Resolution.Ddl.PragmaResolution
public import Belay.Sqlite.Model.Resolution.Ddl.StatementPragma
public import Belay.Sqlite.Model.Resolution.Scope.StatementCatalog

public section

set_option doc.verso true

/-! A view pragma can report a preparation error without changing the catalog. -/

namespace Belay.Sqlite.Model

/-- For every context, state and table choice, the statement resolution of
{lit}`PRAGMA foreign_key_check` is {name}`resolvePragma`: a view-aware table_info does not
change it. Proof sketch: the definition has a separate case for table_info only. -/
theorem resolveStatementPragma_foreignKeyCheck (context : ResolveContext) (state : ResolveState)
    (table : Option Identifier) :
    resolveStatementPragma context state (.foreignKeyCheck table) = resolvePragma state (.foreignKeyCheck table) := by rfl

/-- The statement-level form of {name}`resolvePragma_cases`: for every context, state and pragma
that resolves, either a setting with a value sets the state, or the next state is the state, the
catalog is unchanged and the statement is not control. Proof sketch: a view branch yields a query
or a prepare error with the state unchanged; the other pragmas are {name}`resolvePragma_cases`. -/
theorem resolveStatementPragma_cases {context : ResolveContext} {state next : ResolveState}
    {pragma : Syntax.Pragma} {resolved : Resolved.Statement}
    (ok : resolveStatementPragma context state pragma = .ok (resolved, next)) :
    (∃ setting on, resolved = .setting setting on ∧ next = state.set on setting) ∨
      (next = state ∧ resolved.applyCatalog state.catalog = state.catalog ∧ resolved.isControl = false) := by
  unfold resolveStatementPragma at ok
  split at ok
  · split at ok
    · rename_i table found
      unfold resolveViewTableInfo at ok
      cases read : viewColumns context state.catalog table with
      | ok columns =>
        rw [read] at ok
        cases ok
        exact .inr ⟨rfl, rfl, rfl⟩
      | error issue =>
        rw [read] at ok
        cases issue with
        | noSuchTable name =>
          simp only [readIssueResolution, prepareError, Except.map] at ok
          cases ok
          exact .inr ⟨rfl, rfl, rfl⟩
        | value inner =>
          cases inner <;> simp only [readIssueResolution, issueResolution, prepareError, restrict, Except.map] at ok
          · cases ok
            exact .inr ⟨rfl, rfl, rfl⟩
          · cases ok
    · exact resolvePragma_cases ok
  all_goals exact resolvePragma_cases ok

end Belay.Sqlite.Model
