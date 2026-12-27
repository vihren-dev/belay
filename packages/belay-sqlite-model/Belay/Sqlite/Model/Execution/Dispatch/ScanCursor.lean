module

public import Belay.Sqlite.Model.Execution.Dispatch.StreamScan

public section

set_option doc.verso true

/-! A host can resume one streaming SELECT one native call at a time.
Only a demanded clock reading becomes an external request. -/

namespace Belay.Sqlite.Model
open Belay.Core.Effects

/-- The remaining ordered input and expression cache for one invocation.
Dropping the cursor discards the suffix without evaluating it. -/
structure ScanCursor where
  private mk ::
  /-- The clock source comes from the interpreter at each step. -/
  private projection : Resolved.StepProjection
  /-- Unconsumed occurrences in the order chosen at open. -/
  private remaining : List ResultRow
  /-- Native step identity and expressions computed once in this run. -/
  private clock : StepClock Value

/-- A row has a successor cursor. Completion and faults do not.
A missing answer from the environment is a gap in the interpreter. -/
inductive ScanReply where
  /-- A single projected row, with the next step ready to run. -/
  | row (cells : ResultRow) (next : ScanCursor)
  /-- The remaining input produced no more rows. -/
  | done
  /-- Preserve uncertain faults for the coverage decision. -/
  | failed (reason : Resolved.DemandFailure)

variable {S F G : Type} {Scope : Type → Type → Type 1}

/-- Site one names the scan order. Site zero belongs to the step clock.
Ask once for the whole order so later steps cannot choose it again. -/
def ScanInput.orderRequest (input : ScanInput) (root : RequestScope) :
    Request SqliteRequest (List Nat) :=
  (root.fresh 1 (SqliteRequest.permutation input.rows.length)).1

/-- Start a cursor in the selected order. A handler supplying invalid
indices gets no cursor. Empty and singleton inputs have a unique order
and require no engine question. The producer owns the root. -/
def ScanInput.openCursor (input : ScanInput) (root : RequestScope) :
    Program (Union (Request SqliteRequest) (Basic S F G)) Scope (Option ScanCursor) :=
  let build := fun rows => ScanCursor.mk input.projection
    rows (.start root)
  match input.rows with
  | [] | [_] => .ret (some (build input.rows))
  | _ :: _ :: _ => .call (.left (input.orderRequest root)) fun order =>
    .ret ((input.arrange order).map build)

namespace ScanCursor

/-- Advance only when the host receives a row. A fault ends the cursor. -/
private def reply (p : Resolved.StepProjection) (rest : List ResultRow) :
    Except Resolved.DemandFailure (ResultRow × StepClock Value) → ScanReply
  | .error e => .failed e
  | .ok (row, next) => .row row ⟨p, rest, next.advance⟩

/-- Skip filtered occurrences within the same native step. On the first
missing time, resume by evaluating just this pure row with that reading.
The cache before this row already holds earlier once results. -/
private def pull (p : Resolved.StepProjection) (clock : StepClock Value) :
    List ResultRow → Program (Union (Request SqliteRequest) (Basic S F G)) Scope ScanReply
  | [] => .ret .done
  | cells :: rest =>
    match p.context cells with
    | none => pull p clock rest
    | some ctx =>
      let attempt := p.project (fun _ => none) ctx cells clock
      match attempt with
      | .error (.missing _) => .call (.left clock.question) fun ms =>
        let supplied := StepClock.fromReadings fun id =>
          if id = clock.question.id then some ms else none
        .ret (reply p rest (p.project supplied ctx cells clock))
      | .error (.fault _) | .ok _ => .ret (reply p rest attempt)

/-- Request one visible row or the terminal event. For example, an
empty scan returns done without ever asking for a clock reading. -/
def step (cursor : ScanCursor) :
    Program (Union (Request SqliteRequest) (Basic S F G)) Scope ScanReply :=
  pull cursor.projection cursor.clock cursor.remaining

end ScanCursor
end Belay.Sqlite.Model
