import Lean
import RelationalTests.Solution

set_option doc.verso true

/-! Equality of answers permits extra reads. Check the elaborated bodies of the
workload entry points and the traversals they call against the reviewed forms.
A change to the algorithm requires a new review of the bounds. -/
namespace TraversalAudit
open Lean Belay.Relational Belay.Relational.Aggregate

/-- At limit zero the reader skips even the offset traversal. -/
private def cut {A : Type} (xs : List A) (d n : Nat) : List A :=
  if n = 0 then [] else (xs.drop d).take n

/-- Only cells within the cut can reach the predicate. -/
private def bounded {A : Type} (keep : A → Bool) (xs : List A) (d n : Nat) :=
  (Order.cut xs d n).filter keep

/-- This incorrect traversal reads the entire input before applying a bound.
On a feed with all accepted cells first it gives the same page. -/
private def eager {A : Type} (keep : A → Bool) (xs : List A) (d n : Nat) :=
  ((xs.filter keep).drop d).take n

/-- The workload sends the original feed to the bounded reader. -/
private def page (xs : List (Option Nat)) (d n : Nat) :=
  Order.windowPage Option.isSome xs d n

/-- One unconditional incoming load and one guarded outgoing load per row.
The guard keeps the first full frame intact. -/
private def loop {B : Type} (emit : Acc → B) (pre : Nat) (xs : Array (Option Int)) : Array B := Id.run do
  let mut out := Array.emptyWithCapacity xs.size
  let mut s : Acc := (0,0)
  for i in [:xs.size] do
    if i > pre then s := leave s xs[i-pre-1]!
    s := enter s xs[i]!
    out := out.push (emit s)
  return out

/-- The workload emits its nullable answers in the rolling pass. -/
private def windows (p : Nat) (xs : Array (Option Int)) := rollingWith Solve.finish p xs

/-- Inspect the original term. Unfolding can erase the distinction between traversals. -/
private def body (env : Environment) (name : Name) : Elab.Command.CommandElabM Expr := do
  let some (.defnInfo d) := env.find? name | throwError "expected a definition for {name}"
  return d.value

run_cmd do
  let env := (← getEnv).setExporting false
  for (actual, reviewed) in [(``Order.cut, ``cut), (``Order.windowPage, ``bounded),
      (``Solve.page, ``page), (``rollingWith, ``loop), (``Solve.windows, ``windows)] do
    unless (← body env actual) == (← body env reviewed) do
      throwError "traversal changed in {actual}, check its read bounds against {reviewed}"
  if (← body env ``eager) == (← body env ``bounded) then
    throwError "the traversal check accepted a full-list filter"
  IO.println "Verified five traversal bodies and rejected the full-list filter"

end TraversalAudit
