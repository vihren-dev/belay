module

public import Belay.Sqlite.Model.Catalog.Exec -- shake: keep
public import Belay.Sqlite.Model.Forms.Exec -- shake: keep
public import Belay.Sqlite.Model.Resolution.Scope.Resolved
public import Belay.Sqlite.Model.Resolution.Scope.StatementPrepareError
public import Belay.Sqlite.Model.Resolution.Write.TriggerProgram
public import Belay.Sqlite.Model.Values.Exec -- shake: keep

public section

set_option doc.verso true

/-! A statement can depend on the initial database through a query or a subquery. -/

namespace Belay.Sqlite.Model

/-- Whether a resolved statement reads the initial database: it is a query, or has a subquery, with a
source in it ({name}`Resolved.Query.readsInitial`). A statement that is not a query reads no
initial database, because the resolver gives sources of the initial origin only to queries. -/
def Resolved.Statement.readsInitial : Resolved.Statement → Bool
  | .query main inner => main.readsInitial || inner.any Resolved.Query.readsInitial
  | .createView .. | .createTable .. | .createIndex .. | .createTrigger .. | .addColumn .. | .rewrite _ | .dropColumn .. | .drop ..
  | .begin | .commit | .rollback | .insert .. | .update .. | .upsert .. | .insertSelect .. | .delete .. | .prepareError _
  | .setting .. => false

end Belay.Sqlite.Model
