module

import Belay.Sqlite.Model.Execution.Dispatch.ScriptRun
public import Belay.Sqlite.Model.Execution.State.Connection
public import Belay.Sqlite.Model.Execution.State.Output
public import Belay.Sqlite.Model.Query.Exec -- shake: keep (ADR 0036 D4)
public import Belay.Sqlite.Model.Resolution.Exec -- shake: keep (ADR 0036 D4)

public section

set_option doc.verso true

/-! Observe one read without changing any slot. -/

namespace Belay.Sqlite.Model

/-- Resolve and evaluate a SELECT and its subqueries, using
the current images and counters. For example, an unqualified table can
select TEMP even when MAIN contains a table of the same name. The optional
clock supplies statement time exactly as for a script. -/
def SchemaConnection.observe (connection : SchemaConnection) (context : ResolveContext)
    (query : Syntax.Subquery) (parameters : List Value) (clock : Option Clock := none)
    (index : Nat := 0) (subqueries : List Syntax.Subquery := [])
    (initial : Option Database := none) : Output :=
  let images := connection.state.database
  let run := fun (db : Database) (statement : Resolved.Statement) =>
    let state : SqlState := { database := db, clock := connection.state.clock, counters := connection.state.counters }
    resolvedStepOutput clock index ⟨state, connection.foreignKeys, connection.recursiveTriggers⟩ parameters statement initial
  match resolveSchemaRead context (images.map Database.catalog) query subqueries (initial.map Database.catalog) with
  | .error (.noSuchTable name) => run images.main (.prepareError (.noSuchTable name))
  | .error (.value (.prepare issue)) => run images.main (.prepareError (.expression issue))
  | .error (.value (.restriction _ kind)) => .unmodeled kind.message
  | .ok read => match read.frame images with
    | .error i => .unmodeled s!"FROM source {i} is unavailable. Use the images that resolved the query"
    | .ok frame => run frame (.query read.query read.subqueries)

end Belay.Sqlite.Model
