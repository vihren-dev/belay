module

public import Belay.Sqlite.Model.Resolution.Ddl.ResolveStatement
public import Belay.Sqlite.Model.Resolution.Scope.ResolveStateLaws
import all Belay.Sqlite.Model.Mutation.Ddl.ResolveStatementFactsLaws
import all Belay.Sqlite.Model.Mutation.Ddl.ResolverCertificateLaws

public section

set_option doc.verso true

/-! The catalog that a resolved statement leaves (ADR 0022, D3, slice 4): for a valid resolution state in
execution mode, the catalog that {lit}`Resolved.Statement.applyCatalog` gives for a resolved statement is
valid, and the index of a resolved CREATE INDEX is supported for the width of its table. These are the
facts that the statement theorems of "catalog supported" and of "keys unique" ask for CREATE INDEX. -/

namespace Belay.Sqlite.Model

/-- For every context in execution mode, state, statement and resolution: if the state is valid under the
limits of the profile of the context ({name}`ResolveState.Valid`), the catalog that
{name}`Resolved.Statement.applyCatalog` gives for the resolved statement on the catalog of the state is
valid under the limits. Proof sketch: for transaction control and a setting the catalog does not change;
for every other statement the next state has this catalog ({name}`resolveStatement_certificate`,
{name}`ResolveState.after_of_isControl`) and is valid ({name}`resolveStatement_certificate`). -/
theorem resolveStatement_applyCatalog_valid (context : ResolveContext) (state next : ResolveState)
    (statement : Syntax.Statement) (resolved : Resolved.Statement) (execution : context.mode = .execution)
    (valid : state.Valid context.profile.limits)
    (ok : resolveStatement context state statement = .ok (resolved, next)) :
    (resolved.applyCatalog state.catalog).Valid context.profile.limits := by
  cases control : resolved.isControl
  · have certificate := resolveStatement_certificate context state next statement resolved ok
    have after := certificate.after
    rw [state.after_of_isControl control] at after
    have valid' := certificate.valid execution valid
    rw [after] at valid'
    exact ((ResolveState.valid_iff _ _).mp valid').1
  · rw [Resolved.Statement.applyCatalog_of_control control]
    exact ((ResolveState.valid_iff _ _).mp valid).1

end Belay.Sqlite.Model
