module

public import Belay.Sqlite.Model.Execution.Dispatch.SessionPrepare
import Belay.Sqlite.Model.Catalog.Exec -- shake: keep
import Belay.Sqlite.Model.Query.Exec -- shake: keep
import Belay.Sqlite.Model.Resolution.Exec -- shake: keep

public section

set_option doc.verso true

/-! A direct call and an execution of a live statement share the same journal
and the same branch-preserving session evaluator. -/

namespace Belay.Sqlite.Model

/-- Use a missing clock only when the empty-write criterion holds for
the actual source frame. A read from TEMP may be nonempty even when
the position in MAIN has no rows. -/
def SchemaPlan.recordedClock (plan : SchemaPlan) (h : SqliteHandle) (clock : Option Clock) :
    Option Clock :=
  if clock.isSome || !plan.statement.readsClock then clock else do
    let db ← h.session.state.database.get plan.slot
    let source ← (scanFrame plan.inputs h.session.state.database db).toOption
    guard (SqliteSystem.emptyWrite source plan.statement)
    return fun _ => 0

/-- Retain current settings and trigger bookkeeping. A prepared
program has already resolved its trigger calls. Refresh the operand
layout when an unused companion schema has changed. -/
def PreparedSql.livePlan (p : PreparedSql) (h : SqliteHandle) : SchemaPlan :=
  let c := h.session
  let catalogs := c.state.database.map Database.catalog
  let inputs := if p.plan.inputs.isEmpty then [] else (ReadEnvironment.forWrite catalogs p.plan.slot).inputs
  let after := { p.plan.after with foreignKeys := c.foreignKeys, recursiveTriggers := c.recursiveTriggers }
  { p.plan with inputs, after, bindings := c.state.triggers.getD (TriggerBindings.reload catalogs) }

namespace SqliteSystem

/-- Execute a prepared program after checking its dependencies.
Acquisition stops at the first busy file. In this profile MAIN comes
first and the only remaining pager is private, so a failed acquisition
cannot add a TEMP lock. The first component is the complete projection.
The second supplies covered alternatives only if that projection ended. -/
def executePlan (s : SqliteSystem) (id : Int) (h : SqliteHandle) (p : PreparedSql)
    (profile : Profile) (clock : Option Clock) (index : Nat) (params : List Value)
    (recorded : Bool) : SystemStep × List SystemExecution := Id.run do
  let plan := p.livePlan h
  let statement := plan.statement
  let idle := h.session.state.snapshot.isNone
  let wanted := if !idle && (statement matches .begin) then Requests.empty else p.wanted
  let action := journal (s.locks id h) h.access wanted.main idle statement
  let write := statement.kind matches .write
  match action with
  | .busy => return (s.busy id h write, [])
  | .pending => return (s.busy id (h.withAccess .pending) false, [])
  | .proceed | .blockedCommit =>
    let supplied := if recorded then plan.recordedClock h clock else clock
    let finish := fun (x : SchemaExecution) =>
      if action matches .blockedCommit then s.blockedExecution id h write x
      else SystemExecution.mk x.output (s.publishSession id h plan wanted x)
    let attempts := plan.attempts h.session profile supplied index params
    match attempts.bind (·.mapM _root_.id) with
    | .error reason =>
      let covered := (attempts.toOption.getD []).filterMap fun attempt => attempt.toOption.map finish
      return (.ended reason, covered)
    | .ok [] => return (.ended unmodeledHere, [])
    | .ok (x :: xs) =>
      let primary := finish x
      return (.continued primary.output primary.next (xs.map finish), [])

/-- Finish a direct call or a reprepare. A failed prepare cannot
execute the write. A saved statement remains available for retry. -/
def runCompiled (s : SqliteSystem) (id : Int) (key : Option Int) (context : ResolveContext)
    (clock : Option Clock) (index : Nat) (params : List Value) (recorded : Bool) :
    Except String Preparation → SystemStep × List SystemExecution
  | .error reason => (.ended reason, [])
  | .ok (.failed h code) => (.continued (.error code) (s.putHandle id h) [], [])
  | .ok (.ready h p) =>
    let next := match key with
      | none => h
      | some k => h.save k p
    s.executePlan id next p context.profile clock index params recorded

/-- Execute with the supplied parameter values. The legacy API
reports {lit}`SQLITE_ERROR` on an expired statement. The two later APIs
recompile against the current catalogs and keep the replacement. -/
def preparedCoverage (s : SqliteSystem) (id key : Int) (context : ResolveContext) (clock : Option Clock)
    (index : Nat) (params : List Value) (recorded : Bool := false) :
    SystemStep × List SystemExecution := Id.run do
  let some h := s.handles.lookup id | return (.ended s!"Unknown connection {id}. Execute on a live handle.", [])
  let some p := h.statements.lookup key | return (.ended s!"Unknown statement {key}. Prepare before execution.", [])
  if p.current h then return s.executePlan id h p context.profile clock index params recorded
  match p.api with
  | .v1 => return (.continued (.error 1) s [], [])
  | .v2 | .v3 =>
    return s.runCompiled id (some key) context clock index params recorded
      (h.compile (s.locks id h) context p.api p.sql)

/-- Execute a prepared statement with complete coverage. Use
{name}`preparedCoverage` to inspect witnesses alongside a gap. -/
def stepSql (s : SqliteSystem) (id key : Int) (context : ResolveContext) (clock : Option Clock)
    (index : Nat) (params : List Value) (recorded : Bool := false) : SystemStep :=
  (s.preparedCoverage id key context clock index params recorded).1

/-- A direct call prepares and executes once without keeping a statement
key. The second component retains witnesses when the first reports
incomplete coverage. Use {name}`prepareSql` and {name}`stepSql` to separate the two calls. -/
def sessionCoverage (s : SqliteSystem) (id : Int) (context : ResolveContext) (clock : Option Clock)
    (index : Nat) (sql : Syntax.Statement) (params : List Value) (recorded : Bool := false) :
    SystemStep × List SystemExecution :=
  match s.handles.lookup id with
  | none => (.ended s!"Unknown connection {id}. Execute on a live handle.", [])
  | some h => s.runCompiled id none context clock index params recorded
      (h.compile (s.locks id h) context .v2 sql)

/-- A direct call that requires a complete listing. Use {name}`sessionCoverage`
to inspect the covered orders when one order stops. -/
def runSession (s : SqliteSystem) (id : Int) (context : ResolveContext) (clock : Option Clock)
    (index : Nat) (sql : Syntax.Statement) (params : List Value) (recorded : Bool := false) : SystemStep :=
  (s.sessionCoverage id context clock index sql params recorded).1

/-- Select the actual direct or prepared execution in the same recorded
mode as the row dispatcher. For a prepared call the key selects the SQL. -/
def recordedCall (s : SqliteSystem) (id : Int) (key : Option Int) (ctx : ResolveContext)
    (clock : Option Clock) (index : Nat) (sql : Syntax.Statement) (params : List Value) :=
  match key with
  | none => s.sessionCoverage id ctx clock index sql params true
  | some k => s.preparedCoverage id k ctx clock index params true

end SqliteSystem
end Belay.Sqlite.Model
