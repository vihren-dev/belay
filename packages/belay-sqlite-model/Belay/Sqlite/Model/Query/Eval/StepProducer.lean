module

public import Belay.Sqlite.Model.Query.Eval.StepDelivery
public import Belay.Sqlite.Model.Query.Eval.PossibleSources

public section

set_option doc.verso true

/-! Resolve the production schedule of a single streaming table scan.
The caller supplies rows in the selected scan order before filtering.
Different orders can assign different step readings to the same row. -/

namespace Belay.Sqlite.Model.Resolved

/-- Identify a date expression independent of row values and changing
counters. Bound parameters are fixed for the duration of a scan. The
producer excludes subqueries and aggregate inputs before using this rule. -/
def Expr.onceInScan (e : Expr) : Bool :=
  e.readsBelow 0 && !e.any Expr.isCounter && !e.any Expr.namesSubquery

/-- An aggregate input requires a grouping context outside this scan. -/
private def aggregateInput : Expr → Bool
  | .aggregateValue _ => true
  | .literal _ | .column _ | .parameter _ | .counter _ | .exists _
  | .subquery _ | .now _ | .date .. | .compare .. | .arithmetic .. | .not _ | .isNull ..
  | .cast .. | .coalesce .. | .json .. | .scalar .. | .inQuery .. | .inList ..
  | .and .. | .or .. => false

/-- A scan can project ordinary scalar expressions and clock calls.
Refuse nested queries, aggregates and calls whose error path needs a
separate evaluation schedule. -/
private def eligible (e : Expr) : Bool :=
  !e.any Expr.namesSubquery && !e.any Expr.isFallibleCall &&
    !e.any aggregateInput

/-- Assign a separate expression path to each result column. -/
private def column : Output × Nat → Option (List Nat × Expr)
  | (.scalar e, i) => if eligible e then some ([i], e) else none
  | (.aggregate _, _) => none

/-- Construct a streaming projection for an unsliced table scan.
For example, unixepoch of a parameter is saved, while unixepoch of a
column is evaluated on each reached row. A filter must be clock free
and total. Return {name}`none` for plans requiring a different schedule. -/
def Query.stepProjection (q : Query) (ctx : EvalContext) (source : StepClock.Source) :
    Option StepProjection := do
  if !(q.scansRows && q.having.isNone && q.limit.isNone &&
    q.limitParameter.isNone && q.offsetParameter.isNone) then return ← none
  let [⟨.inner, _, none⟩] := q.sources | none
  if !(q.filter.all fun e => eligible e && !e.readsClock) then return ← none
  let some columns := q.columns.zipIdx.mapM column | none
  return {
    columns, source
    cached := fun _ e => e.onceInScan
    context := fun cells => do
      guard (q.filter.all fun e => truthy (e.evaluate ctx cells).1)
      return ctx
  }

end Belay.Sqlite.Model.Resolved
