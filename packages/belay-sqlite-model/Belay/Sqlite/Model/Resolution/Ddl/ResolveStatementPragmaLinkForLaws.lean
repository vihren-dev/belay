module

public import Belay.Sqlite.Model.Resolution.Ddl.SchemaLinkLaws
public import Belay.Sqlite.Model.Resolution.Ddl.StatementPragma
public import Belay.Sqlite.Model.Resolution.Scope.Context
import Belay.Sqlite.Model.Resolution.Ddl.ResolveStatementFormsForLaws
import all Belay.Sqlite.Model.Resolution.Ddl.SchemaLinkLaws
import all Belay.Sqlite.Model.Resolution.Ddl.StatementPragma
import all Belay.Sqlite.Model.Resolution.Ddl.ViewTableInfo
import all Belay.Sqlite.Model.Resolution.Scope.Context
import all Belay.Sqlite.Model.Resolution.Select.ViewColumns

public section

set_option doc.verso true

namespace Belay.Sqlite.Model

variable (rewriteOk : Catalog → Catalog → Prop)

/-- For every context, state and pragma statement that resolves ({name}`resolveStatementPragma`), the
resolved statement meets {name}`Resolved.Statement.SchemaLinkFor` on the catalog of the state. Proof
sketch: a view branch is a query or a prepare error; every other pragma is
{name}`resolvePragma_schemaLinkFor`. -/
theorem resolveStatementPragma_schemaLinkFor {context : ResolveContext} {state next : ResolveState}
    {pragma : Syntax.Pragma} {resolved : Resolved.Statement}
    (ok : resolveStatementPragma context state pragma = .ok (resolved, next)) :
    resolved.SchemaLinkFor rewriteOk state.catalog := by
  unfold resolveStatementPragma at ok
  split at ok
  · rename_i table
    split at ok
    · unfold resolveViewTableInfo at ok
      cases read : viewColumns context state.catalog table with
      | ok columns =>
        rw [read] at ok
        cases ok
        trivial
      | error issue =>
        rw [read] at ok
        cases issue with
        | noSuchTable name =>
          simp only [readIssueResolution, prepareError, Except.map] at ok
          cases ok
          trivial
        | value inner =>
          cases inner <;> simp only [readIssueResolution, issueResolution, prepareError, restrict, Except.map] at ok
          · cases ok
            trivial
          · cases ok
    · exact resolvePragma_schemaLinkFor rewriteOk ok
  all_goals exact resolvePragma_schemaLinkFor rewriteOk ok

end Belay.Sqlite.Model
