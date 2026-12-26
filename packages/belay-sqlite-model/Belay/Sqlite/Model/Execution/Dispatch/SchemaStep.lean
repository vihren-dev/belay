module

public import Belay.Sqlite.Model.Catalog.Exec -- shake: keep
public import Belay.Sqlite.Model.Execution.Dispatch.ScriptRun
public import Belay.Sqlite.Model.Execution.Dispatch.SchemaTriggers
public import Belay.Sqlite.Model.Execution.State.Connection
public import Belay.Sqlite.Model.Execution.State.Prepared
public import Belay.Sqlite.Model.Execution.State.Output
public import Belay.Sqlite.Model.Execution.State.SqlState
public import Belay.Sqlite.Model.Forms.Exec -- shake: keep
public import Belay.Sqlite.Model.Resolution.Exec -- shake: keep
public import Belay.Sqlite.Model.Values.Exec -- shake: keep
import Belay.Sqlite.Model.Execution.Dispatch.ConnectionStep
import Belay.Sqlite.Model.Execution.Dispatch.ScriptExecution
import Belay.Sqlite.Model.Execution.Dispatch.StepSemantics
import Belay.Sqlite.Model.Query.Exec -- shake: keep

import Belay.Sqlite.Model.Execution.Dispatch.Coverage

public section

set_option doc.verso true

/-! Run a statement with one destination and a family of read sources. -/

namespace Belay.Sqlite.Model

/-- Project the catalog and rows of one live slot. The transaction
boundary, clock, counters and settings belong to the whole connection. -/
def SchemaConnection.focus (connection : SchemaConnection) (slot : SchemaId) : Option Connection := do
  let database ← connection.state.database.get slot
  let snapshot ← match connection.state.snapshot with
    | none => some none
    | some saved => some <$> saved.get slot
  return { state := { database, snapshot, counters := connection.state.counters, clock := connection.state.clock },
           foreignKeys := connection.foreignKeys, recursiveTriggers := connection.recursiveTriggers }

/-- Qualify a preparation diagnostic after the destination is known.
A successful resolution is returned unchanged. -/
def SchemaPlan.diagnose (written : Syntax.Statement) (slot : SchemaId) (s : Resolved.Statement) :
    Resolved.Statement :=
  if let .prepareError error := s then .prepareError (written.destinationError slot error) else s

/-- Prepare one statement. A failed SQL preparation is a modeled result.
An unknown schema under DROP IF EXISTS produces an empty drop. -/
def SchemaConnection.prepareTraced (connection : SchemaConnection) (context : ResolveContext)
    (statement : Syntax.Statement) :
    Except NodeRestriction SchemaPlan × NameTrace :=
  let catalogs := connection.state.database.map Database.catalog
  let bindings := connection.bindings statement
  match connection.focus .main with
  | none => (.error ⟨[], .currentSchema⟩, [])
  | some main =>
    match statementOwner catalogs statement with
    | .error error => (.ok ⟨.main, [], .prepareError error, main.resolveState, false, bindings, none⟩, [])
    | .ok none => (.ok ⟨.main, [], .drop [], main.resolveState, false, bindings, none⟩, [])
    | .ok (some slot) =>
      match connection.focus slot with
      | none => (.error ⟨[], .currentSchema⟩, [])
      | some target =>
        let env := { ReadEnvironment.forWrite catalogs slot with triggers := some bindings }
        let result := resolveStatementRun context target.resolveState statement env
        let trace := result.trace.withConstraints catalogs.main fun origin => match origin with
          | .current owner => catalogs.get owner
          | .initial _ => none
        let inputs := match statement with
          | .pragma .. => []
          | .createIndex .. | .createView .. | .createTrigger .. | .createTableAs .. | .createTable ..
          | .dropIndex .. | .dropView .. | .dropTrigger .. | .dropTable ..
          | .addColumn .. | .renameColumn .. | .dropColumn .. | .renameTable ..
          | .insert .. | .insertSelect .. | .update .. | .delete .. | .select ..
          | .begin _ | .commit | .rollback => env.inputs
        let checkAll := statement matches .pragma (.check _ _ none) none
        let plan := result.drop.bind fun (resolved, after) =>
          let edit := if slot == .main then privateAlter context catalogs statement resolved else .ok none
          match edit with
          | .error (.restricted kind) => .error ⟨[], kind⟩
          | .error (.prepare error) =>
            .ok ⟨slot, [], .prepareError error, target.resolveState, false, bindings, none⟩
          | .ok changed =>
            .ok ⟨slot, inputs, SchemaPlan.diagnose statement slot resolved, after, checkAll, bindings, changed⟩
        (plan, trace)

/-- Prepare a program for execution. Editors can also obtain the partial
name trace on failure with {name}`SchemaConnection.prepareTraced`. -/
def SchemaConnection.prepare (connection : SchemaConnection) (context : ResolveContext)
    (statement : Syntax.Statement) : Except String SchemaPlan :=
  (connection.prepareTraced context statement).1.mapError NodeRestriction.reason

/-- COMMIT alone publishes the working images when a transaction ends. -/
def Resolved.Statement.commits : Resolved.Statement → Bool
    | .commit => true
    | .createView .. | .createTableAs .. | .createTable .. | .createIndex .. | .createTrigger ..
    | .addColumn .. | .drop .. | .rewrite .. | .dropColumn .. | .begin | .rollback
    | .insert .. | .update .. | .upsert .. | .insertSelect .. | .delete ..
    | .prepareError .. | .query .. | .setting .. => false

/-- Install the completed local effect. BEGIN saves all images. ROLLBACK
and transaction-ending errors restore all of them. The counters and settings
always come from the executed alternative, including a failed write. -/
def SchemaConnection.publish (connection : SchemaConnection) (plan : SchemaPlan)
    (next : Connection) : Option SchemaConnection := do
  let state := connection.state
  let updated ← state.database.replace plan.slot next.state.database
  let snapshot := if next.state.snapshot.isSome then some (state.snapshot.getD state.database) else none
  let ended := state.snapshot.isSome && snapshot.isNone
  let database := if ended && !plan.statement.commits then state.snapshot.getD updated else updated
  return { state := { state with database, snapshot, counters := next.state.counters },
           foreignKeys := next.foreignKeys, recursiveTriggers := next.recursiveTriggers }

/-- One complete alternative. Callers must never mix the output of one
alternative with the successor of a different alternative. -/
structure SchemaExecution where
  /-- The statement result. -/
  output : Output
  /-- The connection to use for subsequent statements. -/
  next : SchemaConnection
  /-- Effects and counts from this execution. -/
  run : StatementRun
  /-- The local transition, including the error when execution fails. -/
  transition : SqlTransition

/-- Execute an unqualified integrity check over each database in slot
order. Each pass uses its own table positions, keys and indexes.
Apply the error limit once and return a single success row. -/
def checkAllSchemas (images : Schemas Database) (statement : Resolved.Statement) :
    Except String Resolved.Query := do
  let .query query [] := statement | throw unmodeledHere
  let [{ source := .pragma (.check quick limit none), .. }] := query.sources | throw unmodeledHere
  let mut failures := []
  for (_, image) in images.slots do
    if failures.length >= checkLimit limit then break
    let some rows := image.checkRows quick limit none | throw unmodeledHere
    if rows != [[.text checkOk]] then failures := failures ++ rows
  let rows := if failures.isEmpty then [[.text checkOk]] else failures.take (checkLimit limit)
  return pragmaQuery (.fixed 1 rows) query.names

/-- The check over every image supplies one query. Every other
statement uses the program selected during preparation. -/
def SchemaPlan.program (plan : SchemaPlan) (images : Schemas Database) :
    Except String Resolved.Statement :=
  if plan.checkAll then (checkAllSchemas images plan.statement).map (fun q => .query q [])
  else .ok plan.statement

/-- Install the companion images of one alternative. Its focused
database comes from the local transition during publication. -/
def SchemaConnection.companions (c : SchemaConnection) (run : StatementRun) : SchemaConnection :=
  { c with state := { c.state with database := run.images.getD c.state.database } }

/-- Publish one effect and its matching output. The frame supplies
observation data only. -/
def SchemaPlan.finish (plan : SchemaPlan) (profile : Profile) (connection : SchemaConnection) (target : Connection)
    (statement : Resolved.Statement) (value : Int) (index : Nat) (parameters : List Value)
    (frame : Database) (alternative : StatementRun) : Except String SchemaExecution := do
  let transition := advanceRun index statement target.state alternative
  let output := Output.ofStep value parameters statement { target.state with database := frame } alternative transition
  if let .unmodeled reason := output then throw reason
  let localResult := target.afterStep plan.after alternative.counts transition
  let some staged := (connection.companions alternative).publish plan localResult | throw unmodeledHere
  let rollback := connection.state.snapshot.isSome && staged.state.snapshot.isNone && !statement.commits
  let success := transition matches .next _
  let some edited := staged.installPrivate profile (if success then plan.privateEdit else none)
    | throw unmodeledHere
  let next := edited.rebind connection.state.database plan.slot plan.bindings statement
    success rollback
  return ⟨output, next, alternative, transition⟩

/-- Execute all alternatives against the same entry state. Nested effects
can reach other images. Expressions and result construction use the same scan
frame, which is never installed into a slot. A common failure stops all
orders. Separate results retain successful writes when another order
encounters a gap. -/
def SchemaPlan.attempts (plan : SchemaPlan) (connection : SchemaConnection) (profile : Profile)
    (clock : Option Clock) (index : Nat) (parameters : List Value) :
    Except String (List (Except String SchemaExecution)) := do
  let some target := connection.focus plan.slot | throw unmodeledHere
  let statement ← plan.program connection.state.database
  let some value := statementClock clock index statement | throw clockUnmodeled
  if let some kind := target.state.counters.firstUnknown statement.counterReads then
    throw (counterUnknownReason kind)
  let frame ← (scanFrame plan.inputs connection.state.database target.state.database).mapError fun _ => unmodeledHere
  let run := target.state.statementRun value parameters statement none frame (some connection.state.database)
  if !run.ready then
    return .error unmodeledHere :: incompleteAttemptsWith frame
      (fun stmt alt => plan.finish profile connection target stmt value index parameters frame alt.toRun)
      parameters target statement value
  return (run :: run.alternatives.map StatementRun.Alternative.toRun).map
    (plan.finish profile connection target statement value index parameters frame)

/-- Project to a complete list, for callers that require full coverage.
The first gap stops this projection. -/
def SchemaPlan.execute (plan : SchemaPlan) (connection : SchemaConnection) (profile : Profile)
    (clock : Option Clock) (index : Nat) (parameters : List Value) :
    Except String (List SchemaExecution) := do
  let attempts ← plan.attempts connection profile clock index parameters
  attempts.mapM id

/-- Resolve once and retain each covered order alongside gaps. Errors
before the read frame is available affect the whole statement. -/
def SchemaConnection.attempts (connection : SchemaConnection) (context : ResolveContext)
    (clock : Option Clock) (index : Nat) (statement : Syntax.Statement) (parameters : List Value) :
    Except String (List (Except String SchemaExecution)) := do
  let plan ← connection.prepare context statement
  plan.attempts connection context.profile clock index parameters

/-- Run one written statement with its values. Re-resolve against the
images left by the preceding statement. -/
def SchemaConnection.step (connection : SchemaConnection) (context : ResolveContext)
    (clock : Option Clock) (index : Nat) (statement : Syntax.Statement) (parameters : List Value) :
    Except String (List SchemaExecution) := do
  let attempts ← connection.attempts context clock index statement parameters
  attempts.mapM id

/-- The selected traversal of a script, with its continuation. -/
structure SchemaRun where
  /-- Outputs in statement order, including SQL errors. -/
  outputs : List Output
  /-- The full session after the last modeled statement. -/
  connection : SchemaConnection

/-- Follow the first execution of each statement, just as a local script
does. An unsupported statement ends the run without executing its suffix. -/
def runSchemaScript (context : ResolveContext) (clock : Option Clock) (index : Nat)
    (connection : SchemaConnection) : List (Syntax.Statement × List Value) → SchemaRun
  | [] => ⟨[], connection⟩
  | (statement, parameters) :: rest =>
    match connection.step context clock index statement parameters with
    | .error reason => ⟨[.unmodeled reason], connection⟩
    | .ok [] => ⟨[.unmodeled unmodeledHere], connection⟩
    | .ok (first :: _) =>
      let later := runSchemaScript context clock (index + 1) first.next rest
      ⟨first.output :: later.outputs, later.connection⟩

end Belay.Sqlite.Model
