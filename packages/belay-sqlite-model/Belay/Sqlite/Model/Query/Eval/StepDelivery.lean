module

public import Belay.Sqlite.Model.Expressions.Exec

public section

set_option doc.verso true

/-! The producer supplies rows in evaluation order and tells us which
ones reach projection. Only a streamed row crosses a native step here. -/

namespace Belay.Sqlite.Model.Resolved

/-- Inputs shared by every row in one projection. For instance, a SELECT
can assign each output column its own singleton site. -/
structure StepProjection where
  /-- Expression paths are stable across rows and distinct across sites. -/
  columns : List (List Nat × Expr)
  /-- The producer supplies the ordinary context for each reached row.
  Return {name}`none` for a row discarded before projection. -/
  context : List Value → Option EvalContext
  /-- Read by the question identity of the current native call. -/
  source : StepClock.Source
  /-- Identify the sites evaluated once in this plan. Use a constant
  false predicate when all expressions run on every row. -/
  cached : List Nat → Expr → Bool

namespace StepProjection

/-- For a streaming SELECT each delivered row ends a native step.
A sorter or a write can produce an entire buffer in one step. -/
inductive Mode where
  /-- The host can stop the producer after each result. -/
  | stream
  /-- The producer must finish before the first result is visible. -/
  | buffer

/-- The state after projecting the requested part of a producer. -/
inductive Status where
  /-- Reached the end of the supplied rows. The caller handles any terminal native call. -/
  | finished (clock : StepClock Value)
  /-- The host declined another call. No claim of exhaustion follows. -/
  | stopped (clock : StepClock Value)
  /-- Preserve both ordinary faults and missing input identities. -/
  | failed (reason : DemandFailure)

/-- Preserve rows already delivered before a fault or missing input. -/
structure Output where
  /-- Received in production order. A failed buffer exposes no rows. -/
  rows : List (List Value)
  /-- The reason projection stopped, even when the visible prefix is empty. -/
  status : Status

/-- Share the step across columns and stop at the first fault. For
example, a failing first column suppresses a clock demand in the next. -/
def project (p : StepProjection) (ctx : EvalContext) (cells : List Value) :
    TimedRow.Eval (List Value) :=
  let r : TimedRow := ⟨ctx, cells, p.source, p.cached⟩
  p.columns.mapM fun (site, e) => do
    let (value, fault) ← r.project site e
    if fault != .none then throw (.fault fault)
    return value

/-- A host limit counts delivered rows. It never limits the producer
inside an already started buffer. Use {name}`none` to consume all rows.
The returned clock advances only after each streamed row. -/
def deliver (p : StepProjection) (mode : Mode) (s : StepClock Value)
    (rows : List (List Value)) (limit : Option Nat := none) : Output := Id.run do
  if limit == some 0 then return ⟨[], .stopped s⟩
  let mut clock := s
  let mut output := #[]
  for cells in rows do
    let some ctx := p.context cells | continue
    match p.project ctx cells clock with
    | .error reason =>
      let visible := match mode with
        | .stream => output.toList
        | .buffer => []
      return ⟨visible, .failed reason⟩
    | .ok (row, next) =>
      output := output.push row
      match mode with
      | .stream =>
        clock := next.advance
        if limit == some output.size then return ⟨output.toList, .stopped clock⟩
      | .buffer => clock := next
  if let some n := limit then
    if n ≤ output.size then return ⟨output.toList.take n, .stopped clock⟩
  return ⟨output.toList, .finished clock⟩

end StepProjection
end Belay.Sqlite.Model.Resolved
