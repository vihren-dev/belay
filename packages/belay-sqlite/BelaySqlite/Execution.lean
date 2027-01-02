import BelaySqlite.Decision
import BelaySqlite.Prepare.Statement
import BelaySqlite.State

set_option doc.verso true

/-! Resolve, execute and publish one statement. The program returns the reply
and the actual successor together. Only a reply advances the session. -/

namespace BelaySqlite
open Belay.Sqlite.Model BelayFoundations.Exec

/-- Where a reply came from. A prepare error retains the failing trace.
For a control error the handle identifies the unsuccessful operation. -/
inductive Origin where
  /-- SQLite rejected the statement during preparation. -/
  | prepareError (reason : PrepareError) (trace : NameTrace) (log : VisitLog)
  /-- The statement reached execution. Keep the specific write or expression error. -/
  | executed (handle : Prepared) (failure : Option RuntimeError)

/-- A delivered reply with its diagnostic information. -/
structure Result where
  /-- The observation at the single-connection interface. -/
  reply : Reply
  /-- Details for clients that distinguish preparation from execution. -/
  origin : Origin

/-- Live inputs to a statement implementation. A prepared handle supplies
the profile and bound syntax. No runtime decisions come from its cache. -/
structure Frame where
  /-- Handle checked at this call. -/
  handle : Prepared
  /-- Values for this execution after the binding check. -/
  values : List Value
  /-- Visible database, transaction snapshot, settings and counters. -/
  connection : Connection
  /-- Clock value for this statement, zero when unused. -/
  now : Int
  /-- Zero-based statement position for decision addresses. -/
  index : Nat

/-- Extend execution with a checked implementation of another statement family.
Return a gap on each branch outside its support. -/
abbrev Evaluate := Frame → Program Ops Effect

/-- The standalone engine supports transaction control and setting changes.
Use this continuation when no additional family is installed. -/
def unsupported : Evaluate := fun f =>
  .gap s!"Statement {f.index} has no execution rule. Pass an Evaluate function that supports it."

/-- Run the built-in control rules or consult the supplied implementation.
For example, a nested BEGIN reaches publication, where it returns an error. -/
def dispatch (evaluate : Evaluate) (f : Frame) : Program Ops Effect :=
  match f.handle.bound with
  | .begin => .ret .begin
  | .commit => .ret .commit
  | .rollback => .ret .rollback
  | .setting name on => .ret (.setting name on)
  | .prepareError .. | .query .. | .createTable .. | .createView .. | .createIndex ..
  | .createTrigger .. | .addColumn .. | .drop .. | .rewrite .. | .dropColumn ..
  | .insert .. | .update .. | .upsert .. | .insertSelect .. | .delete .. => evaluate f

/-- Publish one effect and its counts. Read the next session from publication,
even on a failed write. Resolution only predicted the catalog. -/
def deliver (s : Session) (p : Prepared) (effect : Effect) : Result × Session :=
  let (reply, next) := s.connection.publish effect
  let reason := match effect with
    | .error e .. => some e
    | .begin | .commit | .rollback | .setting .. | .done .. | .rows .. => none
  (⟨reply, .executed p reason⟩, s.advance next)

/-- Continuation for an already checked handle and values. Call
{lit}`step` to validate these inputs. Check the clock first, then each
counter the statement may read, before calling the extension. -/
def execute (evaluate : Evaluate) (s : Session) (p : Prepared) (values : List Value) :
    Program Ops (Result × Session) :=
  match s.statementClock p.bound with
  | none => .gap "Supply a clock for this statement"
  | some now =>
    match s.connection.counters.firstUnknown p.bound.counterReads with
    | some kind => .gap s!"Supply the value of the {repr kind} counter"
    | none =>
      (dispatch evaluate ⟨p, values, s.connection, now, s.index⟩).bind fun effect =>
        .ret (deliver s p effect)

/-- Handle failures before dispatch. A prepare error advances the index.
An unsupported node or binding stops without a SQLite reply. -/
def beforeExecution (s : Session) : Stop → Program Ops (Result × Session)
  | .failed e _ trace log =>
    .ret (⟨.error 1, .prepareError e trace log⟩, s.advance s.connection)
  | .restricted issue .. =>
    .gap s!"Cannot prepare statement {s.index} at path {issue.path}. {issue.kind.message}"
  | .binding _ error => .gap s!"Check the bound values: {repr error}"

/-- Build a finite execution program. This entry always uses execution mode.
Supply an optional extension and a handle for the same written statement.
The binding and runtime checks run on every call. -/
def step (profile : Profile) (request : Request) (s : Session)
    (evaluate : Evaluate := unsupported)
    (hint : Option { p : Prepared // p.written = request.written } := none) :
    Program Ops (Result × Session) :=
  match request.check profile s.connection.resolveState (execute evaluate s) hint with
  | .error stop => beforeExecution s stop
  | .ok program => program

/-- Re-execute with new bindings, even after the profile or catalog changes.
The saved syntax is the source for fresh resolution on a cache miss. -/
def resumePrepared (profile : Profile) (p : Prepared) (values : List Value) (s : Session)
    (evaluate : Evaluate := unsupported) : Program Ops (Result × Session) :=
  step profile ⟨p.written, values⟩ s evaluate (some ⟨p, rfl⟩)

/-- An in-memory receipt tied to the exact input, including the clock
schedule, public decisions and implementation. Keep the inputs with the log
when transporting a receipt. A bare answer list has no input identity. -/
structure Receipt (profile : Profile) (request : Request) (s : Session)
    (evaluate : Evaluate) (u : World Public) where
  /-- All encountered operations, in order. -/
  answers : List Answer

/-- Replay a receipt against its original statement and public environment.
A rejected receipt is distinct from a reached gap. -/
def Receipt.check {profile : Profile} {request : Request} {s : Session} {evaluate : Evaluate}
    {u : World Public} (r : Receipt profile request s evaluate u) :
    Option (End (Result × Session)) :=
  validate u (step profile request s evaluate) r.answers

/-- Save the answers on the concrete path, with the original input as
the receipt's index. Keep this value to replay in the same environment. -/
def capture (profile : Profile) (request : Request) (s : Session) (evaluate : Evaluate)
    (u h : World Public) : Receipt profile request s evaluate u :=
  ⟨record (world u h) (step profile request s evaluate)⟩

end BelaySqlite
