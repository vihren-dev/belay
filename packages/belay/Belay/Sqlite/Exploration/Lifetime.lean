module

public import Belay.Sqlite.Exploration.StatementLaws
import all Belay.Sqlite.Exploration.Statement

public section

set_option doc.verso true

/-! Calls which create and dispose of handles and saved statements.
Use ordinary whole-system transitions on every compatible layout. -/

namespace Belay.Sqlite.Exploration
open Belay.Sqlite.Model

/-- Request preparation without executing the resulting statement. -/
structure PrepareRequest where
  /-- Caller-assigned connection ID. -/
  handle : Int
  /-- Fresh key on that connection. -/
  key : Int
  /-- One statement to compile. -/
  sql : Syntax.Statement
  /-- SQLite prepare variant controls re-preparation. -/
  api : PrepareApi := .v2
  /-- Resolution profile and execution mode. -/
  context : ResolveContext := ⟨.pinned, .execution⟩

/-- Execute an existing prepared statement to completion with the
complete set of bindings supplied by the caller. -/
structure PreparedRequest where
  /-- Owner of the statement. -/
  handle : Int
  /-- Saved key on that connection. -/
  key : Int
  /-- Complete parameter values for this execution. -/
  params : List Value := []
  /-- Context for re-preparation. -/
  context : ResolveContext := ⟨.pinned, .execution⟩

/-- A connection or idle statement transition. Only successful creation
and disposal are modeled. Preparation also supports SQL failures. -/
inductive Lifetime where
  /-- Open a private database or a shared file. -/
  | connect (handle : Int) (file : Option String)
  /-- Dispose of a connection. -/
  | close (handle : Int)
  /-- Save a prepared statement, or return an observed SQL error. -/
  | prepare (request : PrepareRequest)
  /-- Release an idle prepared statement. -/
  | finalize (handle key : Int)

/-- Use the same handle operations as ordinary evaluation. Return the
successor on both success and a modeled SQL error. -/
def Lifetime.apply (action : Lifetime) (s : SqliteSystem) :
    Except String (SqliteSystem × Option Nat) :=
  match action with
  | .connect h file => (s.openConnection h file).map (·, none)
  | .close h => (s.close h).map (·, none)
  | .prepare p => s.prepareResult p.handle p.key p.context p.api p.sql
  | .finalize h key => (s.finalizeSql h key).map (·, none)

/-- Classify an unavailable operation as a restriction. Preserve the
primary error code and the handle after a failed SQL preparation. -/
def Lifetime.step (action : Lifetime) (s : SqliteSystem) : SystemStep × List SystemExecution :=
  match action.apply s with
  | .error msg => (.ended msg, [])
  | .ok (next, none) => (.continued (.done 0) next [], [])
  | .ok (next, some code) => (.continued (.error code) next [], [])

/-- Compare a primary result code. Zero means success. -/
def State.checkLifetime (s : State) (action : Lifetime) (code : Nat)
    (inputs : Inputs := {}) (maxCandidates : Option Nat := none) :
    Except ExplorationError CheckResult :=
  s.checkSearch (fun c => c.fallback Resolved.expressionListingBudget action.step)
    SqlReply.projection (if code = 0 then .done 0 else .error code) inputs maxCandidates

/-- Use ordinary prepared execution with the supplied environment.
Partial executions carry their reported alternatives separately. -/
def PreparedRequest.step (call : PreparedRequest) (inputs : Inputs) (t : SqliteSystem) :=
  t.preparedCoverage call.handle call.key call.context inputs.clock inputs.index call.params true

/-- Compare a complete execution of a live prepared statement. The
prepared plan determines the SQL and remains available for reuse. -/
def State.checkPrepared [DecidableEq α] [DecidableEq β] (s : State) (call : PreparedRequest)
    (p : ReplyProjection α β) (wanted : β) (inputs : Inputs := {})
    (maxCandidates : Option Nat := none) : Except ExplorationError CheckResult :=
  s.checkSearch (fun c => c.fallback Resolved.expressionListingBudget (call.step inputs))
    p wanted inputs maxCandidates

end Belay.Sqlite.Exploration
