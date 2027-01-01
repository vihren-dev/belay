module

public import BelaySqlite.Prepare.Bindings

public section

set_option doc.verso true

/-! Preparation records what the resolver saw. It cannot change a connection.
A handle caches no physical snapshots, bound values or runtime decisions. -/

namespace BelaySqlite
open Belay.Sqlite.Model

/-- A successful preparation. Keep the handle across calls to the same statement,
for example when supplying another set of values. The proof fields prevent a
caller from substituting a different bound statement, trace or parameter shape. -/
structure Prepared where
  /-- Profile and mode used to resolve names and limits. -/
  context : ResolveContext
  /-- Catalog, transaction snapshot and settings before resolution. -/
  input : ResolveState
  /-- Original syntax, including insertion order, column lists and subqueries. -/
  written : Syntax.Statement
  /-- The resolver's statement. For example, an INSERT from a query retains
  the mapping from query positions to destination columns here. -/
  bound : Resolved.Statement
  /-- Predicted resolution state. Only execution can publish a successor. -/
  predicted : ResolveState
  /-- Occurrences in diagnostic order, including their original paths. -/
  trace : NameTrace
  /-- Operand rewrites and query decisions in expanded scopes, in visit order. -/
  log : VisitLog
  /-- Highest slot before rewriting, or no width for malformed syntax. -/
  width : Option Nat
  /-- Running the resolver on these inputs yields exactly this success,
  predicted state, name trace and visit log. -/
  resolved : resolveWithEvidence context input written = ⟨.ok (bound, predicted), trace, log⟩
  /-- The resolved statement carries no SQLite prepare error. -/
  accepted : bound.prepareError? = none
  /-- The saved width comes from the original syntax. -/
  shape : width = parameterWidth written

/-- The three outcomes of preparing a statement. For example, a missing table
can give a SQLite error, while a schema outside the current catalog can give
a model restriction. Both retain the trace up to the point of failure. -/
inductive Preparation where
  /-- A handle that can be checked against the current connection. -/
  | ready (handle : Prepared)
  /-- SQLite reports this error. Keep the resolver's predicted state for diagnostics. -/
  | failed (error : PrepareError) (predicted : ResolveState) (trace : NameTrace) (log : VisitLog)
  /-- Resolution reached a support boundary at the given node. -/
  | restricted (issue : NodeRestriction) (trace : NameTrace) (log : VisitLog)

/-- Resolve once before inspecting bindings or demand, even for {lit}`LIMIT 0`.
Use {name}`Mode.execution` for requests and {name}`Mode.description` for schema
description. For example, {lean}`Syntax.Statement.commit` needs no slots. -/
def prepare (context : ResolveContext) (state : ResolveState) (written : Syntax.Statement) : Preparation :=
  match h : resolveWithEvidence context state written with
  | ⟨.error issue, trace, log⟩ => .restricted issue trace log
  | ⟨.ok (bound, predicted), trace, log⟩ =>
    match ok : bound.prepareError? with
    | some error => .failed error predicted trace log
    | none => .ready ⟨context, state, written, bound, predicted, trace, log,
        parameterWidth written, h, ok, rfl⟩

/-- Recover the domain result and name trace. A SQLite prepare error stays
inside success, while a support restriction keeps its node path. -/
def Preparation.erase : Preparation → Except NodeRestriction (Resolved.Statement × ResolveState) × NameTrace
  | .ready p => (.ok (p.bound, p.predicted), p.trace)
  | .failed error predicted trace _ => (.ok (.prepareError error, predicted), trace)
  | .restricted issue trace _ => (.error issue, trace)

/-- Compare every logical input to name resolution. The saved catalog matters
even when the active catalog is unchanged. No physical data is cached. -/
def Prepared.current (p : Prepared) (context : ResolveContext) (state : ResolveState) : Bool :=
  decide (p.context.profile = context.profile ∧ p.context.mode = context.mode ∧ p.input = state)

/-- Reuse only a current handle. On a mismatch, prepare the saved statement
under the caller's context and state, including any new diagnostic. -/
def Prepared.refresh (p : Prepared) (context : ResolveContext) (state : ResolveState) : Preparation :=
  if p.current context state then .ready p else prepare context state p.written

/-- A request keeps one written statement with its values in slot order.
Omit the values to leave every parameter unbound. -/
structure Request where
  /-- Syntax returned by translation, before any rewrites. -/
  written : Syntax.Statement
  /-- Positional values, with NULL for a gap before a later slot. -/
  values : List Value := []

/-- A reason that dispatch cannot start. A binding problem is a host check,
separate from a SQLite error and a resolver restriction. -/
inductive Stop where
  /-- A SQLite prepare error and the recorded occurrences. -/
  | failed (error : PrepareError) (predicted : ResolveState) (trace : NameTrace) (log : VisitLog)
  /-- A resolver support gap and the recorded occurrences. -/
  | restricted (issue : NodeRestriction) (trace : NameTrace) (log : VisitLog)
  /-- A value or slot outside the checked interface. Keep the handle for retry. -/
  | binding (handle : Prepared) (error : BindingError)

/-- Validate the current values before calling the runtime continuation.
Supply a continuation that checks runtime support against the live session on
each call. Its result can include any successor, error or set of observations.
The continuation receives no previous support decision. -/
private def Preparation.use {α : Type} (result : Preparation) (values : List Value)
    (runtime : Prepared → List Value → α) : Except Stop α :=
  match result with
  | .failed e predicted trace log => .error (.failed e predicted trace log)
  | .restricted issue trace log => .error (.restricted issue trace log)
  | .ready p => match checkBindings p.context.profile p.width values with
    | .error e => .error (.binding p e)
    | .ok bound => .ok (runtime p bound)

/-- Check one execution request. A cached handle can be offered only for
this syntax. Omit the hint for fresh resolution. The mode is always execution. -/
def Request.check {α : Type} (request : Request) (profile : Profile) (state : ResolveState)
    (runtime : Prepared → List Value → α)
    (hint : Option { p : Prepared // p.written = request.written } := none) : Except Stop α :=
  let context : ResolveContext := ⟨profile, .execution⟩
  let result := match hint with
    | none => prepare context state request.written
    | some handle => handle.val.refresh context state
  result.use request.values runtime

end BelaySqlite
