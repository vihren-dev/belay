module

public import Belay.Sqlite.Model.Catalog.Exec -- shake: keep
public import Belay.Sqlite.Model.Forms.Exec -- shake: keep
public import Belay.Sqlite.Model.Resolution.Scope.Context
public import Belay.Sqlite.Model.Resolution.Scope.ReadEnvironment
public import Belay.Sqlite.Model.Resolution.Scope.Errors
public import Belay.Sqlite.Model.Resolution.Scope.Restrictions
public import Belay.Sqlite.Model.Resolution.Scope.Traced
public import Belay.Sqlite.Model.Resolution.Write.Assignments
public import Belay.Sqlite.Model.Resolution.Write.ForeignKeyPlan
public import Belay.Sqlite.Model.Resolution.Write.StableSelfReads
public import Belay.Sqlite.Model.Resolution.Write.TriggerProgram
public import Belay.Sqlite.Model.Values.Exec -- shake: keep
import Belay.Sqlite.Model.Resolution.Write.ConflictPolicy
import Belay.Sqlite.Model.Resolution.Write.InsertQueries
import Belay.Sqlite.Model.Resolution.Write.ResolveTriggers

public section

set_option doc.verso true

/-! The trigger programs of a write (ADR 0018, D5). SQLite prepares, with a write, the program
of every trigger that the write fires, and of every trigger that the writes of those programs
and of the foreign-key actions fire in turn, each trigger once; an error in any of them is a
prepare error of the write. Resolution follows the same closure over {lit}`FireRequest`:
the writes that may fire triggers, with the conflict algorithm that their programs inherit. -/

namespace Belay.Sqlite.Model

/-- A write that may fire triggers: its table, its event (an UPDATE with its {lit}`SET`
columns), whether its own triggers fire (not for the DELETE of DROP TABLE, and for the rows that
REPLACE deletes only with recursive triggers on), the conflict algorithm of the write, which the programs that it fires
inherit, and whether it is a statement of a trigger's body, whose foreign keys resolution checks
here. -/
structure FireRequest where
  /-- The catalog position of the written table. -/
  table : Nat
  /-- The event of the write. -/
  event : Resolved.TriggerEvent
  /-- Whether the triggers of the table fire. -/
  fire : Bool := true
  /-- The conflict algorithm of the write, none for its default. -/
  algorithm : Option ConflictAlgorithm := none
  /-- Whether the write is a statement of a trigger's body. -/
  body : Bool := false
  /-- The slot of the written table. Foreign-key actions stay in this slot. -/
  slot : SchemaId := .main
  deriving Repr, DecidableEq

/-- The triggers that fire for the request, in order within each phase. -/
def Catalog.triggersFiring (catalog : Catalog) (request : FireRequest) (env : ReadEnvironment := {}) :
    List TriggerSource :=
  if !request.fire then [] else
  match catalog.tableAt request.table with
  | none => []
  | some shape => (catalog.boundTriggers request.table env).filter fun source =>
    (triggerEvent shape.columns source.definition.event).fires request.event

/-- SQLite prepares BEFORE triggers before AFTER triggers. Within each phase
preserve the loaded order, including TEMP triggers on a persistent table. -/
def Catalog.firedTriggers (catalog : Catalog) (request : FireRequest) (env : ReadEnvironment := {}) :
    List TriggerSource :=
  let fired := catalog.triggersFiring request env
  fired.filter (·.definition.time == .before) ++ fired.filter (·.definition.time == .after)

/-- The write of a step of a program that a write with the conflict algorithm fires: the step's
own algorithm unless the write has one, as SQLite's {lit}`codeTriggerProgram` chooses it. -/
def Resolved.Step.request (algorithm : Option ConflictAlgorithm) : Resolved.Step → Option FireRequest
  | .insert table _ _ own _ slot => some { table, slot, event := .insert, algorithm := algorithm <|> own, body := true }
  | .update table assignments _ _ slot => some { table, slot, event := .update (some (assignments.map (·.1))), algorithm, body := true }
  | .delete table _ _ slot => some { table, slot, event := .delete, algorithm, body := true }
  | .query .. | .raise .. => none

/-- The foreign-key write of a request ({name}`ForeignKeyWrite`). -/
def FireRequest.write (catalog : Catalog) (request : FireRequest) : ForeignKeyWrite :=
  let shape := catalog.tableAt request.table
  match request.event with
  | .insert => .insert true (shape.any fun shape => (catalog.writePolicy request.table shape request.algorithm).keys.contains .replace)
  | .delete => .delete
  | .update set => .update ((shape.map (·.changedColumns (set.getD []))).getD [])

/-- The writes of the actions of the foreign keys of a request, which a request runs with foreign
keys on, besides its programs; their programs inherit ABORT. UPDATE OF matching reads selected
assigned columns from {name}`actionEvents`, before generated dependencies are added. -/
def FireRequest.keyRequests (catalog : Catalog) (links : List ForeignKeyLink) (request : FireRequest) : List FireRequest :=
  (actionEvents catalog links request.table (request.write catalog)).map fun (child, event) =>
    { table := child, slot := request.slot, event, algorithm := some .abort }

/-- Whether the request is an INSERT or an UPDATE that may delete rows by REPLACE: a key of its
policy ({name}`Catalog.writePolicy`) has the algorithm REPLACE. -/
def FireRequest.mayReplace (catalog : Catalog) (request : FireRequest) : Bool :=
  !(request.event matches .delete) && (catalog.tableAt request.table).any fun shape =>
    (catalog.writePolicy request.table shape request.algorithm).keys.contains .replace

/-- The DELETE of the rows that a request may delete by REPLACE ({name}`FireRequest.mayReplace`):
with recursive triggers on, a DELETE that fires the triggers of the table, whose programs
inherit REPLACE, as SQLite's {lit}`sqlite3GenerateConstraintChecks` gives REPLACE to the delete
of the row; with them off and foreign keys on, for an INSERT, a DELETE that fires no trigger,
for the actions of its keys; else none. -/
def FireRequest.replaceRequests (catalog : Catalog) (keys recursive : Bool) (request : FireRequest) :
    List FireRequest :=
  if !request.mayReplace catalog then []
  else if recursive then [{ table := request.table, slot := request.slot, event := .delete, algorithm := some .replace }]
  else if keys && request.event == .insert then [{ table := request.table, slot := request.slot, event := .delete, fire := false }]
  else []

/-- The writes that a request runs besides its programs: with foreign keys on, its
{name}`FireRequest.keyRequests`, and its {name}`FireRequest.replaceRequests`. -/
def FireRequest.followUps (catalog : Catalog) (keys recursive : Bool) (request : FireRequest) : List FireRequest :=
  (if keys then request.keyRequests catalog catalog.foreignKeyLinks else []) ++
    request.replaceRequests catalog keys recursive

/-- Use the requested slot for trigger lookup and local key actions. The
read environment for each body statement is chosen during its resolution. -/
def FireRequest.environment (catalog : Catalog) (env : ReadEnvironment) (request : FireRequest) :
    Option (Catalog × ReadEnvironment) :=
  match env.catalogs with
  | none => some (catalog, env)
  | some catalogs => (catalogs.get request.slot).map fun current => (current, { env with focus := some request.slot })

/-- The programs of the closure of the requests, from the programs so far, with fuel for the
requests: each request resolves the triggers that it fires and have no program yet, adds the
writes of their bodies and its {name}`FireRequest.followUps`; a request
of a body checks its foreign keys ({name}`Catalog.foreignKeyIssues`). Requests left past the fuel
are {name}`RestrictionKind.triggerForm`. -/
def triggerClosure (context : ResolveContext) (catalog : Catalog) (keys recursive : Bool)
    (env : ReadEnvironment) :
    Nat → List FireRequest → List FireRequest → List Resolved.Program →
      Except NodeRestriction (Except PrepareError (List Resolved.Program))
  | 0, _, work, programs => if work.isEmpty then pure (.ok programs) else throw (triggerRestriction .triggerForm)
  | _ + 1, _, [], programs => pure (.ok programs)
  | fuel + 1, seen, request :: rest, programs => do
    let some (current, read) := request.environment catalog env | throw (triggerRestriction .currentSchema)
    if keys && request.body then
      match current.foreignKeyIssues request.table (request.write current) with
      | .error error => return .error error
      | .ok deferred => if deferred then throw (triggerRestriction .deferredForeignKey)
    let mut programs := programs
    let mut next : List FireRequest := request.followUps current keys recursive
    for source in current.firedTriggers request read do
      let matchesSource := fun (program : Resolved.Program) =>
        program.owner == source.owner && program.trigger == source.position
      let program ← match programs.find? matchesSource with
        | some program => pure (.ok program)
        | none => resolveProgram context current source.position source.definition read source.owner
      match program with
      | .error error => return .error error
      | .ok program =>
        if !programs.any matchesSource then programs := programs ++ [program]
        next := next ++ program.body.filterMap (·.request request.algorithm)
    let fresh := next.eraseDups.filter fun item => !seen.contains item && !rest.contains item
    triggerClosure context catalog keys recursive env fuel (seen ++ fresh) (rest ++ fresh) programs

/-! The trigger programs of a resolved write (ADR 0018, D5): the closure of its request
({name}`Belay.Sqlite.Model.triggerClosure`), the newest trigger first, and the restriction of a
{lit}`BEFORE UPDATE` or {lit}`BEFORE DELETE` trigger that writes its own table, whose result
SQLite documents as undefined. -/

/-- The request of a resolved write ({name}`FireRequest`): its table and event, and for the
DELETE of DROP TABLE with foreign keys on, one that fires no trigger of the table; none for a
statement that writes no row or populates a fresh table without triggers. -/
def Resolved.Statement.fireRequest (keys : Bool) : Resolved.Statement → Option FireRequest
  | .insert table _ _ _ _ => some { table, event := .insert }
  | .upsert table _ _ _ algorithm _ _ => some { table, event := .insert, algorithm }
  | .insertSelect table _ _ _ _ algorithm _ _ => some { table, event := .insert, algorithm }
  | .update table assignments _ _ _ _ => some { table, event := .update (some (assignments.map (·.1))) }
  | .delete table _ _ _ _ => some { table, event := .delete }
  | .drop (table :: _) _ => if keys then some { table, event := .delete, fire := false } else none
  | .drop [] _ | .createTableAs .. | .createTable .. | .createView .. | .createIndex .. | .createTrigger ..
  | .addColumn .. | .rewrite _ | .dropColumn .. | .begin | .commit
  | .rollback | .prepareError _ | .query .. | .setting .. => none

/-- The tables that the requests write, with the writes that they cause through the programs
that they fire and their {name}`FireRequest.followUps`, each request once; none when requests
are left past the fuel. -/
def writtenTables (catalog : Catalog) (keys recursive : Bool) (programs : List Resolved.Program)
    (env : ReadEnvironment) :
    Nat → List FireRequest → List FireRequest → Option (List TableRef)
  | 0, _, work => if work.isEmpty then some [] else none
  | _ + 1, _, [] => some []
  | fuel + 1, seen, request :: rest => do
    let some (current, _) := request.environment catalog env | none
    let fired := programs.filter fun program =>
      request.fire && program.targetSchema == request.slot && program.table == request.table && program.event.fires request.event
    let next := request.followUps current keys recursive ++ fired.flatMap (·.body.filterMap (·.request request.algorithm))
    let fresh := next.eraseDups.filter fun item => !seen.contains item && !rest.contains item
    (⟨request.slot, request.table⟩ :: ·) <$> writtenTables catalog keys recursive programs env fuel (seen ++ fresh) (rest ++ fresh)

/-- The fuel of a closure over the catalog: enough for the requests of the catalog's triggers and
foreign keys in the cases that the model describes. -/
def closureFuel (catalog : Catalog) : Nat := 8 * (catalog.length + catalog.foreignKeyLinks.length + 1)

/-- A trigger chain can visit each live schema through TEMP body writes.
Use the same per-catalog allowance for each reachable set of definitions. -/
def triggerFuel (catalog : Catalog) (env : ReadEnvironment) : Nat :=
  match env.catalogs with
  | none => closureFuel catalog
  | some catalogs => closureFuel catalogs.main + closureFuel catalogs.temp +
      (catalogs.attached.map fun entry => closureFuel entry.value).sum

/-- Whether the program is a {lit}`BEFORE UPDATE` or {lit}`BEFORE DELETE` program that writes
its own table, directly or through what its writes cause ({name}`writtenTables`), or past the
fuel. -/
def Resolved.Program.writesOwnTable (catalog : Catalog) (keys recursive : Bool) (programs : List Resolved.Program)
    (program : Resolved.Program) (env : ReadEnvironment := {}) : Bool :=
  match program.time, program.event with
  | .before, .update _ | .before, .delete =>
    let start := program.body.filterMap (·.request none)
    ((writtenTables catalog keys recursive programs env (triggerFuel catalog env) start start).map
      (·.contains ⟨program.targetSchema, program.table⟩)).getD true
  | .before, .insert | .after, .insert | .after, .update _ | .after, .delete => false

/-- The programs with one more inserted before the first program of an older trigger, so that
the newest trigger comes first. -/
def insertNewest (program : Resolved.Program) : List Resolved.Program → List Resolved.Program
  | [] => [program]
  | first :: rest => if program.trigger ≥ first.trigger then program :: first :: rest else first :: insertNewest program rest

/-- Closure can discover UPDATE OF triggers in separate requests. Restore
the order of the full TEMP hash before the newest-first local programs. -/
def orderedPrograms (env : ReadEnvironment) (programs : List Resolved.Program) : List Resolved.Program :=
  match env.catalogs with
  | none => programs.foldr insertNewest []
  | some catalogs =>
    let cross := env.bindings.firingOrder.filterMap fun name => do
      let (position, _) ← catalogs.temp.findTrigger name
      programs.find? fun p => p.owner == .temp && p.targetSchema != .temp && p.trigger == position
    cross ++ (programs.filter fun p => p.owner == p.targetSchema).foldr insertNewest []

/-- The trigger programs of a resolved write over the catalog, with foreign keys
checked when {lit}`keys` is set and with recursive triggers on when {lit}`recursive` is set: the
closure of its request, the newest trigger first; a prepare
error of a program; or a restriction, such as {name}`RestrictionKind.triggerWritesOwnTable`, or
{name}`RestrictionKind.triggerForm` for {lit}`ON CONFLICT DO UPDATE` on a table with a trigger,
whose UPDATE triggers the closure does not follow. A statement that writes no row has none. -/
def triggerPrograms (context : ResolveContext) (catalog : Catalog) (keys recursive : Bool)
    (statement : Resolved.Statement) (env : ReadEnvironment := {}) :
    Except NodeRestriction (Except PrepareError (List Resolved.Program)) := do
  let some request := statement.fireRequest keys | pure (.ok [])
  let request := { request with slot := env.focus.getD .main }
  if statement.updatesOnConflict && catalog.triggersOn request.table env then throw (triggerRestriction .triggerForm)
  match ← triggerClosure context catalog keys recursive env (triggerFuel catalog env) [request] [request] [] with
  | .error error => pure (.error error)
  | .ok programs =>
    if programs.any (·.writesOwnTable catalog keys recursive programs env) then throw (triggerRestriction .triggerWritesOwnTable)
    pure (.ok (orderedPrograms env programs))

/-! The state of name resolution between statements: the catalog, the catalog that an open
transaction saved, and the settings of {lit}`PRAGMA foreign_keys` (ADR 0018, D4) and
{lit}`PRAGMA recursive_triggers` (ADR 0019, D2), with the step of a statement that is not
transaction control and the step of a write, which checks its foreign keys when they are on. -/

/-- Whether a write reads a counter that the model does not describe in it
({name}`RestrictionKind.connectionCounterRead`): {lit}`last_insert_rowid()` in an INSERT, an INSERT from
a query (it gives another value for each row that the query streams) or an upsert, or
{lit}`total_changes()` in a write that runs a trigger program or the action of a foreign key. -/
def Resolved.Statement.readsCounterInWrite (statement : Resolved.Statement) (runsOtherRows : Bool) : Bool :=
  let reads := statement.counterReads
  (reads.contains .lastInsertRowid && statement matches .insert .. | .insertSelect .. | .upsert ..) ||
    (reads.contains .totalChanges && runsOtherRows)

/-- An INSERT with automatic keys must visit each proposed row, even when
it has no triggers or foreign keys. A skipped row can advance the sequence. -/
def Resolved.Statement.allocates (catalog : Catalog) : Resolved.Statement → Bool
  | .insert target .. | .upsert target .. | .insertSelect target .. =>
    (catalog.tableAt target).any (·.autoIncrement)
  | .update .. | .delete .. | .drop .. | .createTableAs .. | .createTable .. | .createView .. | .createIndex ..
  | .createTrigger .. | .addColumn .. | .rewrite _ | .dropColumn .. | .begin | .commit
  | .rollback | .prepareError _ | .query .. | .setting .. => false

/-- The state after a write ({name}`ResolveState.withCatalog`): with
foreign keys on, the write checks its keys ({name}`foreignKeyCheck`); it gets the programs of the
triggers that it may fire ({name}`triggerPrograms`) with the settings, whose writes check their
keys with foreign keys on; and with a key to check, a program or an automatic allocation, the rules that it runs row by
row ({name}`Resolved.Statement.withRules`), with the profile's trigger depth limit and the
settings. A prepare error of its keys or of a program leaves the state as it was. A counter read that
the model does not describe in the write is a restriction ({name}`Resolved.Statement.readsCounterInWrite`). -/
def ResolveState.withWrite (context : ResolveContext) (state : ResolveState)
    (result : StatementResolution) (env : ReadEnvironment := {}) : Except NodeRestriction (Resolved.Statement × ResolveState) := do
  let (statement, next) ← state.withCatalog result
  let keys ← if state.foreignKeys then foreignKeyCheck state.catalog statement else pure (.ok false)
  match keys with
  | .error error => return (.prepareError error, state)
  | .ok keys =>
    match ← triggerPrograms context state.catalog state.foreignKeys state.recursiveTriggers statement env with
    | .error error => return (.prepareError error, state)
    | .ok programs =>
      let actions := if state.foreignKeys then
        ((statement.fireRequest true).map fun request => request.keyRequests state.catalog state.catalog.foreignKeyLinks).getD []
        else []
      if statement.readsCounterInWrite (!programs.isEmpty || !actions.isEmpty) then
        throw { path := [], kind := .connectionCounterRead }
      else if keys || !programs.isEmpty || statement.allocates state.catalog then
        let rules : Resolved.WriteRules :=
          { depth := context.profile.limits.triggerDepth, keys := state.foreignKeys,
            recursive := state.recursiveTriggers, programs, slot := env.focus.getD .main }
        return (statement.withRules rules, next)
      else return (statement, next)

/-! The steps from a resolution of a statement to the next state of a script, with the name trace.
The trace of the statement is the trace of its resolution: the step after the resolution (the
foreign keys and the trigger programs of {lit}`ResolveState.withWrite`) decides no name of the
statement. -/

/-- The state after a write ({name}`ResolveState.withWrite`) with the trace of the resolution of the
write. A prepare error of the keys or of a trigger program keeps the trace: the write resolved before
it. -/
def ResolveState.withWriteTraced (context : ResolveContext) (state : ResolveState) (result : TracedResolution)
    (env : ReadEnvironment := {}) : Traced NodeRestriction (Resolved.Statement × ResolveState) :=
  ⟨state.withWrite context result.drop env, result.trace⟩

end Belay.Sqlite.Model
