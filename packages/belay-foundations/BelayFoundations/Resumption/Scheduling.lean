import BelayFoundations.Resumption.Consumption

set_option doc.verso true

/-! Schedule two cursor tasks by dispatching one segment at a time.
Both tasks return unit and suspend at their own yield points. -/
namespace BelayFoundations.Resumption.Schedule
open BelayFoundations.Exec
variable {I : Interface} {E S T : Type}

/-- Keep a dispatch counter and one optional checkpoint per task.
An absent checkpoint marks a retired task. -/
abbrev Pair (S T : Type) := Nat × Option S × Option T

/-- Run one selected task segment and embed the new task state into
the scheduler state. A task return marks it retired and yields
silently. A task yield preserves the event and keeps its checkpoint. -/
def dispatch (step : Move I E S Unit) (s : S) (put : Option S → T) :
    Program I (Unit ⊕ (Option E × T)) :=
  (step s).bind fun
    | .inl () => .ret (.inr (none,put none))
    | .inr (e,t) => .ret (.inr (e,put (some t)))

/-- Advance one segment of one task per dispatch. When both tasks
are active, run the selection program with the dispatch counter.
True selects the left task and false selects the right. When one
task is active, run it directly. When neither task is active,
return {lean}`()`. This scheduler gives no fairness guarantee. -/
def interleave (choose : Nat → Program I Bool) (left : Move I E S Unit)
    (right : Move I E T Unit) : Move I E (Pair S T) Unit
  | (_,none,none) => .ret (.inl ())
  | (i,some a,none) => dispatch left a fun s => (i+1,s,none)
  | (i,none,some b) => dispatch right b fun t => (i+1,none,t)
  | (i,some a,some b) => (choose i).bind fun pick =>
    if pick then dispatch left a fun s => (i+1,s,some b)
    else dispatch right b fun t => (i+1,some a,t)

/-- Start the dispatch counter at zero with both tasks active at their
given checkpoints. -/
def both (s : S) (t : T) : Pair S T := (0,some s,some t)

end BelayFoundations.Resumption.Schedule
