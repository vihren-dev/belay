module

public import Belay.Sqlite.Model.Execution.Dispatch.ScriptRun
public import Belay.Sqlite.Model.Execution.State.System
import Belay.Sqlite.Model.Mutation.Exec

public section

set_option doc.verso true

/-! Execute one complete statement at a time. A successor includes every connection so
that later observations constrain the same execution. -/

namespace Belay.Sqlite.Model

/-- One possible response paired with all the state after that response. -/
structure SystemExecution where
  /-- The result seen by the caller. -/
  output : Output
  /-- The successor shared by all handles. -/
  next : SqliteSystem

/-- One sequential call. An SQL error has a successor. A restriction ends this execution. -/
inductive SystemStep where
  /-- The model traversal followed by any other permitted executions. -/
  | continued (output : Output) (next : SqliteSystem) (others : List SystemExecution)
  /-- The model cannot determine the effects of this operation. -/
  | ended (reason : String)

/-- Enumerate all represented outcomes, with the model traversal first. -/
def SystemStep.executions : SystemStep → List SystemExecution
  | .continued output next others => { output, next } :: others
  | .ended _ => []

/-- Apply the same surrounding state to each possible execution of a statement. -/
def SystemStep.lift (publish : Connection → SqliteSystem) : RunStep → SystemStep
  | .ended reason => .ended reason
  | .continued output next others =>
    .continued output (publish next) (others.map fun x => ⟨x.output, publish x.next⟩)

namespace SqliteSystem

/-- Determine access before looking at row counts. Even an update of zero rows needs
write access. Preparation errors never execute the write. -/
def request (sql : Syntax.Statement) (resolved : Resolved.Statement) : FileAccess :=
  match resolved with
  | .begin =>
    if let .begin mode := sql then
      match mode with
      | .plain | .deferred => .unlocked
      | .immediate => .reserved
      | .exclusive => .exclusive
    else .unlocked
  | .commit | .rollback | .setting .. | .prepareError _ => .unlocked
  | .drop [] _ => .reader
  | .query q nested =>
    if sql matches .pragma (.setting ..) then .unlocked
    else if (sql matches .pragma ..) || q.readsCurrent || nested.any Resolved.Query.readsCurrent then .reader
    else .unlocked
  | .createTableAs .. | .createTable .. | .createView .. | .createTrigger .. | .createIndex .. | .addColumn ..
  | .drop (_ :: _) _ | .rewrite .. | .dropColumn .. | .insert .. | .upsert .. | .insertSelect ..
  | .update .. | .delete .. => .reserved

/-- Keep the strongest access already acquired by the transaction. -/
def acquire (held wanted : FileAccess) : FileAccess :=
  match held with
  | .unlocked => wanted
  | .reader => if wanted == .unlocked then held else wanted
  | .reserved | .pending | .exclusive => held

/-- A busy write resets the change count. If the insert ran before the commit failed,
its last rowid remains visible even though the transaction was rolled back. -/
def busyState (s : SqliteSystem) (id : Int) (h : SqliteHandle) (write : Bool)
    (attempt : Connection) : SqliteSystem :=
  let old := h.current.state
  let rowid := attempt.state.counters.lastInsertRowid
  let counters := if write then { old.counters with changes := some 0, lastInsertRowid := rowid }
    else old.counters
  s.update id h { h.current with state := { old with counters } }

/-- A lock failure before execution leaves the transaction available for retry. -/
def busy (s : SqliteSystem) (id : Int) (h : SqliteHandle) (write : Bool) : SystemStep :=
  .continued (.error 5) (s.busyState id h write h.current) []

/-- A busy implicit commit discards every tentative database. A constraint with
{lit}`FAIL` still attempts to commit the partial change, so the caller gets busy.
An aborted statement keeps its own error. Test each alternative separately. -/
def implicitCommit (s : SqliteSystem) (id : Int) (h : SqliteHandle) (write : Bool)
    (primary : Except String StatementExecution) (transition : SqlTransition)
    (others : Except String (List StatementExecution.Traced)) : SystemStep :=
  let finish := fun (x : StatementExecution) (t : SqlTransition) =>
    let out := if x.output.isError && !(haltError t matches some .constraintFail) then
      x.output else Output.error 5
    SystemExecution.mk out (s.busyState id h write x.next)
  match primary, others with
  | .error reason, _ | _, .error reason => .ended reason
  | .ok x, .ok xs =>
    let first := finish x transition
    .continued first.output first.next (xs.map fun y => finish y.execution y.transition)

/-- The possible outcomes of rollback journal arbitration. -/
inductive Journal where
  /-- Execute with the requested lock. -/
  | proceed
  /-- Cannot acquire a requested lock. -/
  | busy
  /-- A blocked COMMIT retains its writes and prevents new readers. -/
  | pending
  /-- A statement may execute, but cannot commit changes implicitly. -/
  | blockedCommit

/-- Decide contention on one shared file before looking at row counts. -/
def journal (peers : List FileAccess) (held wanted : FileAccess) (idle : Bool)
    (resolved : Resolved.Statement) : Journal := Id.run do
  if peers.isEmpty then return .proceed
  if resolved matches .commit then
    if held == .reserved || held == .pending then return .pending
    return .proceed
  if wanted == .exclusive || (wanted == .reserved && peers.any (· != .reader)) then
    return .busy
  if wanted == .reader && held == .unlocked &&
      peers.any (fun a => a == .pending || a == .exclusive) then
    return .busy
  if wanted == .reserved && idle && !(resolved matches .begin) then return .blockedCommit
  return .proceed

/-- Apply default rollback-journal contention to one resolved statement. Readers
can coexist with a reserved writer. A failed explicit commit prevents new readers
until the writer retries, rolls back or closes. -/
def dispatch (s : SqliteSystem) (id : Int) (h : SqliteHandle) (sql : Syntax.Statement)
    (index : Nat) (parameters : List Value) (resolved : Resolved.Statement) (after : ResolveState)
    (value : Int) (computation : StatementRun) (transition : SqlTransition) : SystemStep := Id.run do
  let nested := (resolved matches .begin) && h.current.state.snapshot.isSome
  let wanted := if nested then FileAccess.unlocked else request sql resolved
  let held := h.access
  let peers := s.locks id h
  let normal := SystemStep.lift (s.update id (h.withAccess (acquire held wanted)))
    (ranScriptStep index parameters h.current resolved after value computation transition)
  let write := resolved.kind matches .write
  match journal peers held wanted h.current.state.snapshot.isNone resolved with
  | .proceed => return normal
  | .busy => return s.busy id h write
  | .pending => return s.busy id (h.withAccess .pending) false
  | .blockedCommit =>
    return s.implicitCommit id h write
      (StatementExecution.ofRun parameters h.current resolved after value computation transition)
      transition (StatementExecution.ofAlternatives index parameters h.current resolved after value computation)

/-- Execute on the MAIN projection for comparison with the single-image script semantics.
This projection omits catalog loading and prepared statement invalidation, even
when TEMP is empty. Use {lit}`runSession` for connection programs.
Use the same context, clock, position
and bindings as {name}`runScriptStep`. For example, use index zero and no bindings for
the first constant query. -/
def run (s : SqliteSystem) (id : Int) (context : ResolveContext) (clock : Option Clock)
    (index : Nat) (statement : Syntax.Statement) (parameters : List Value) : SystemStep :=
  match s.handles.lookup id with
  | none => .ended s!"Unknown connection {id}. Execute on a live handle."
  | some h =>
    runScriptStepWith .ended (s.dispatch id h statement index parameters)
      context clock index h.current statement parameters

/-- A sufficient test for an empty write whose outcome cannot depend on the clock.
An empty UPDATE target bypasses all assignments. The support check can still inspect
the filter, so exclude clock reads, subqueries and fallible calls there.
For INSERT SELECT require an empty projection source, empty supporting
scans, a clock-free filter and no expression defaults or RETURNING. -/
def emptyWrite (db : Database) : Resolved.Statement → Bool
  | .update target _ filter [] [] none =>
    (db.table target).any (·.rows.isEmpty) &&
      filter.toList.all fun e => !e.readsClock && !e.any Resolved.Expr.isFallibleCall && !e.any Resolved.Expr.namesSubquery
  | .insertSelect _ cells q [] [] _ subs _ =>
    q.emptyScan db && subs.all (Resolved.Query.emptyInner db) && q.filter.all (!·.readsClock) &&
      ((Resolved.fixedCells cells).filterMap Resolved.Cell.expression?).isEmpty
  | _ => false

/-- Check for a clock-independent empty write on the selected handle.
Use this only when an observation supplies no time. -/
def canOmitClock (s : SqliteSystem) (id : Int) (context : ResolveContext) (statement : Syntax.Statement) : Bool :=
  (statement matches .update .. | .insertSelect ..) &&
    (s.handles.lookup id).any fun h =>
      (resolveStatement context h.current.resolveState statement).toOption.any fun pair =>
        pair.1.readsClock && emptyWrite h.current.state.database pair.1

/-- Run one recorded statement through {name}`run`. A missing reading can stand
for any clock only when {name}`canOmitClock` certifies the write. For example,
an empty UPDATE can skip a timestamp assignment. Supply the observed clock
whenever the recording includes one. -/
def runRecorded (s : SqliteSystem) (id : Int) (context : ResolveContext) (clock : Option Clock)
    (index : Nat) (statement : Syntax.Statement) (parameters : List Value) : SystemStep :=
  let supplied := if clock.isNone && s.canOmitClock id context statement then some (fun _ => 0) else clock
  s.run id context supplied index statement parameters

end SqliteSystem

end Belay.Sqlite.Model
