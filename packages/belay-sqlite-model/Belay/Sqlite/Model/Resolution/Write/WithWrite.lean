module

import Belay.Sqlite.Model.Resolution.Write.ForeignKeyResolution
import Belay.Sqlite.Model.Resolution.Write.StatementCounterReads
import Belay.Sqlite.Model.Resolution.Write.TriggerRules
public import Belay.Sqlite.Model.Catalog.Exec -- shake: keep
public import Belay.Sqlite.Model.Forms.Exec -- shake: keep
public import Belay.Sqlite.Model.Resolution.Scope.Context
public import Belay.Sqlite.Model.Resolution.Scope.ResolveState
public import Belay.Sqlite.Model.Resolution.Scope.Resolved
public import Belay.Sqlite.Model.Resolution.Scope.Restrictions
public import Belay.Sqlite.Model.Resolution.Scope.StatementPrepareError
public import Belay.Sqlite.Model.Resolution.Write.TriggerProgram
public import Belay.Sqlite.Model.Values.Exec -- shake: keep

public section

set_option doc.verso true

/-! The state of name resolution between statements: the catalog, the catalog that an open
transaction saved, and the settings of {lit}`PRAGMA foreign_keys` (ADR 0018, D4) and
{lit}`PRAGMA recursive_triggers` (ADR 0019, D2), with the step of a statement that is not
transaction control and the step of a write, which checks its foreign keys when they are on. -/

namespace Belay.Sqlite.Model

/-- Whether a write reads a counter that the model does not describe in it
({name}`RestrictionKind.connectionCounterRead`): {lit}`last_insert_rowid()` in an INSERT, an INSERT from
a query (it gives another value for each row that the query streams) or an upsert, or
{lit}`total_changes()` in a write that runs a trigger program or the action of a foreign key. -/
def Resolved.Statement.readsCounterInWrite (statement : Resolved.Statement) (runsOtherRows : Bool) : Bool :=
  let reads := statement.counterReads
  (reads.contains .lastInsertRowid && statement matches .insert .. | .insertSelect .. | .upsert ..) ||
    (reads.contains .totalChanges && runsOtherRows)

/-- The state after a write ({name}`ResolveState.withCatalog`): with
foreign keys on, the write checks its keys ({name}`foreignKeyCheck`); it gets the programs of the
triggers that it may fire ({name}`triggerPrograms`) with the settings, whose writes check their
keys with foreign keys on; and with a key to check or a program, the rules that it runs row by
row ({name}`Resolved.Statement.withRules`), with the profile's trigger depth limit and the
settings. A prepare error of its keys or of a program leaves the state as it was. A counter read that
the model does not describe in the write is a restriction ({name}`Resolved.Statement.readsCounterInWrite`). -/
def ResolveState.withWrite (context : ResolveContext) (state : ResolveState)
    (result : StatementResolution) : Except NodeRestriction (Resolved.Statement × ResolveState) := do
  let (statement, next) ← state.withCatalog result
  let keys ← if state.foreignKeys then foreignKeyCheck state.catalog statement else pure (.ok false)
  match keys with
  | .error error => return (.prepareError error, state)
  | .ok keys =>
    match ← triggerPrograms context state.catalog state.foreignKeys state.recursiveTriggers statement with
    | .error error => return (.prepareError error, state)
    | .ok programs =>
      let actions := if state.foreignKeys then
        ((statement.fireRequest true).map fun request => request.keyRequests state.catalog state.catalog.foreignKeyLinks).getD []
        else []
      if statement.readsCounterInWrite (!programs.isEmpty || !actions.isEmpty) then
        throw { path := [], kind := .connectionCounterRead }
      else if keys || !programs.isEmpty then
        let rules : Resolved.WriteRules :=
          { depth := context.profile.limits.triggerDepth, keys := state.foreignKeys,
            recursive := state.recursiveTriggers, programs }
        return (statement.withRules rules, next)
      else return (statement, next)

end Belay.Sqlite.Model
