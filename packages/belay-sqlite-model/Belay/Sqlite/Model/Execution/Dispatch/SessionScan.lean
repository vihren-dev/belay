module

import Belay.Sqlite.Model.Execution.Dispatch.ScriptExecution
public import Belay.Sqlite.Model.Execution.Dispatch.StreamScan
public import Belay.Sqlite.Model.Execution.Dispatch.DelayedCopy

public section

set_option doc.verso true

/-! A selected streaming order has one execution trace. The host can
finish or reset that trace before submitting another statement. -/

namespace Belay.Sqlite.Model
open Belay.Core.Effects

/-- Pair the observed prefix with the system available after closing
the cursor. A missing input or uncertain fault does not authorize a
successor. Inspect the delivery status before claiming completion. -/
structure ScanExecution where
  /-- All rows received, in order, and the terminal or stopping event. -/
  delivery : Resolved.StepProjection.Output
  /-- State after completion or cleanup, absent for uncovered execution. -/
  closed : Option SqliteSystem

/-- A stopped scan can release its cursor without computing later rows.
Only certain faults admit the ordinary function error. Neither an
unknown fault nor an absent reading can justify advancing the session. -/
private def scanEffect (o : Resolved.StepProjection.Output) (db : Database) : Option Effect :=
  match o.status with
  | .finished _ | .stopped _ => some (.ok db)
  | .failed (.fault .must) => some (.error (.functionError, db))
  | .failed (.missing _) | .failed (.fault .may) | .failed (.fault .none) => none

/-- Execute one order of a streaming read, using the active program
including any reprepare. For example, stopping after one row avoids a
clock request on the next step. A blocked or ineligible read returns
none so the caller can dispatch elsewhere. A missing reading returns
the reached prefix with no successor. This function covers only the
chosen order. The caller must allocate a fresh root for each invocation. -/
def SqliteSystem.scanCall? (s : SqliteSystem) (id : Int) (key : Option Int)
    (ctx : ResolveContext) (sql : Syntax.Statement) (params : List Value) (index : Nat)
    (root : RequestScope) (source : StepClock.Source)
    (choose : List ResultRow → List Nat) (stop : Option Nat := none) : Option ScanExecution := do
  let (h, p) ← s.activeProgram id key ctx sql
  let plan := p.livePlan h
  guard (journal (s.locks id h) h.access p.wanted.main h.session.state.snapshot.isNone
    plan.statement matches .proceed)
  let target ← h.session.focus plan.slot
  let o ← plan.streamScan? h.session params root source choose stop
  let closed := (scanEffect o target.state.database).map fun effect =>
    let run : StatementRun := { effect, ready := true }
    let tr := advanceRun index plan.statement target.state run
    let out := match effect with
      | .ok _ => Output.rows (o.rows.map fun row => Bags.Bag.ofList [row])
      | .error (e, _) => .error e.primaryCode
    s.publishSession id h plan p.wanted ⟨out, plan.readSuccessor h.session, run, tr⟩
  return ⟨o, closed⟩

end Belay.Sqlite.Model
