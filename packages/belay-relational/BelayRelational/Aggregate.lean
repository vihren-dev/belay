import BelayRelational.Order
import BelayFoundations.Math.Fold

set_option doc.verso true

/-! Ordered contraction uses Foundations Combine. The executable moving
kernel specializes to exact integer contributions with optional absence. -/
namespace Belay.Relational.Aggregate
open BelayFoundations
variable {A B I J W : Type}

/-- Exact signed sum and number of contributing values. Use the zero pair initially. A zero sum with
positive count is observable. -/
abbrev Acc := Int × Nat

/-- Merge adjacent exact sums and counts by adding both coordinates. The zero pair is neutral. -/
def combine : Combine Acc where
  unit := (0,0)
  add a b := (a.1+b.1, a.2+b.2)
  assoc _ _ _ := by simp [Int.add_assoc,Nat.add_assoc]
  left _ := by simp
  right _ := by simp

/-- Add a present integer and increment the count. A missing value leaves both coordinates unchanged. -/
def enter (s : Acc) (x : Option Int) : Acc :=
  match x with
  | none => s
  | some v => (s.1 + v,s.2 + 1)

/-- Remove a previously counted value. A missing value is a no-op. Use this only when membership is
known because natural subtraction saturates. -/
def leave (s : Acc) (x : Option Int) : Acc :=
  match x with
  | none => s
  | some v => (s.1 - v,s.2 - 1)

/-- Ignore missing values and return the exact sum and count. An empty list gives the zero pair.
Intermediate machine overflow is outside this observation. -/
def summarize (xs : List (Option Int)) : Acc :=
  let vs := xs.filterMap id
  (vs.sum,vs.length)

/-- After n rows, take the half-open interval ending at n with at most the preceding count plus one
rows. Bounds clip against the list. -/
def frame (pre : Nat) (xs : List (Option Int)) (n : Nat) :=
  Order.slice xs (n - (pre+1)) n

/-- Recompute a fresh summary per row. Use zero preceding rows for singleton frames. -/
def reference (pre : Nat) (xs : List (Option Int)) :=
  (List.range xs.length).map fun i => summarize (frame pre xs (i+1))

/-- Emit a chosen projection of the exact state at each position. Use identity to retain both fields.
A finalizer cannot recover intermediate overflow. -/
def rollingWith (emit : Acc → B) (pre : Nat) (xs : Array (Option Int)) : Array B := Id.run do
  let mut out := Array.emptyWithCapacity xs.size
  let mut s : Acc := (0,0)
  for i in [:xs.size] do
    if i > pre then s := leave s xs[i-pre-1]!
    s := enter s xs[i]!
    out := out.push (emit s)
  return out

/-- Return all raw rolling summaries in input order. For example, zero preceding rows makes each
result depend only on the current value. -/
def rolling (pre : Nat) (xs : Array (Option Int)) := rollingWith id pre xs

/-! Two contributions can cancel, as in {assert}`summarize [some 2, none, some (-2)] = (0,2)`. -/

end Belay.Relational.Aggregate
