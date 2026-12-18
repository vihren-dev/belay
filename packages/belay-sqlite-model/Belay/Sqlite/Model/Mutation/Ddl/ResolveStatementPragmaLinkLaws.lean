module

public import Belay.Sqlite.Model.Mutation.Ddl.ResolveStatementFormsLaws
public import Belay.Sqlite.Model.Resolution.Ddl.StatementPragma
import Belay.Sqlite.Model.Resolution.Ddl.ResolveStatementPragmaLinkForLaws
import all Belay.Sqlite.Model.Mutation.Ddl.ResolveStatementFormsLaws

public section

set_option doc.verso true

/-! The link of a resolved PRAGMA statement to its catalog (ADR 0022, D3, slice 4). A
{lit}`PRAGMA table_info` of a view reads the columns of the view
({lit}`viewColumns`), so its proof has a case for each result of that read. -/

namespace Belay.Sqlite.Model

/-- For every context, state and pragma statement that resolves ({name}`resolveStatementPragma`), the
resolved statement meets {name}`Resolved.Statement.SchemaLink` on the catalog of the state. Proof
sketch: a view branch is a query or a prepare error; every other pragma is
{name}`resolvePragma_schemaLink`. -/
theorem resolveStatementPragma_schemaLink {context : ResolveContext} {state next : ResolveState}
    {pragma : Syntax.Pragma} {resolved : Resolved.Statement}
    (ok : resolveStatementPragma context state pragma = .ok (resolved, next)) :
    resolved.SchemaLink state.catalog := by
  simp only [Resolved.Statement.schemaLink_iff] at ⊢
  exact resolveStatementPragma_schemaLinkFor (fun before after => before.sameOutline after = true)
    ok

end Belay.Sqlite.Model
