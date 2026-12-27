module

public import Belay.Sqlite.Model.Execution.State.Output

public section

set_option doc.verso true

/-! Successful row deliveries under fixed host control. The caller
must separately justify the state effects and cleanup of an early stop. -/

namespace Belay.Sqlite.Model

/-- Distinguish reaching DONE from reading the last available row.
For example, stopping after the second row of a two-row result does
not observe DONE. -/
structure RowDelivery (α : Type) where
  /-- Projected values in the order actually consumed. -/
  rows : List α
  /-- Whether the next step returned DONE before any requested stop. -/
  exhausted : Bool
  deriving DecidableEq, Repr

namespace RowDelivery

variable {α S : Type}

/-- Read to completion with {name}`none` or stop after the requested
number of rows. A request past the last row observes DONE. -/
def observe (project : ResultRow → α) (stop : Option Nat) (xs : List ResultRow) :
    RowDelivery α :=
  ⟨(xs.map project).take (stop.getD xs.length), stop.all (xs.length < ·)⟩

/-- Select up to three deliveries paired with {lit}`s` to preserve
matches for {lit}`wanted` and diversity without enumerating all
arrangements. The fixed length
determines exhaustion independently of order. Use only for successors
that are independent of order within the supplied result. -/
def examples [DecidableEq α] (project : ResultRow → α) (stop : Option Nat)
    (wanted : RowDelivery α) (s : S) (r : Bags.Ranked ResultRow) :
    List (RowDelivery α × S) :=
  let sample := sampleRows r
  let rows := (r.map project).prefixExamples (sample.map project)
    (stop.getD sample.length) wanted.rows
  rows.map fun ys => (⟨ys, stop.all (sample.length < ·)⟩, s)

/-- Combine listed alternatives without mixing their lengths or tie
groups. An empty list contributes no observation. -/
def choices [DecidableEq α] (project : ResultRow → α) (stop : Option Nat)
    (wanted : RowDelivery α) (s : S) (rs : List (Bags.Ranked ResultRow)) :
    List (RowDelivery α × S) :=
  rs.flatMap (examples project stop wanted s)

end RowDelivery
end Belay.Sqlite.Model
