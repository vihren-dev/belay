module

public import Belay.Sqlite.Model.Values.Core.Requests
public import Belay.Sqlite.Model.Values.DateTime.Demand

public section

set_option doc.verso true

/-! A native step shares a clock reading on demand. A prepared execution
also keeps the values of expressions that SQLite evaluates only once. -/

namespace Belay.Sqlite.Model
open Belay.Core.Effects

/-- State for one execution of a prepared statement. Use the result type
of the cached expressions for {lit}`α`. Start anew on each execution. -/
structure StepClock (α : Type) where
  private mk ::
  /-- Reserve direct request site zero at the invocation root for time. -/
  private root : RequestScope
  /-- A reading of zero is a supplied value. Only absence means unread. -/
  private current : Option {x : Int // SqliteRequest.clock.permits x} := none
  /-- Keys identify resolved sites including the enclosing cache scope. -/
  private saved : List (List Nat × α) := []

namespace StepClock

variable {α : Type}

/-- Start at step zero with a fresh invocation root. -/
def start (root : RequestScope) : StepClock α := { root }

/-- The invocation path stays fixed until reset or finalization. -/
def invocation (s : StepClock α) : List Nat := s.root.path

/-- Tag of direct questions in the allocator. -/
private abbrev requestTag : Nat := 0

/-- Site reserved for the shared native reading at the invocation root. -/
private abbrev clockSite : Nat := 0

/-- The current native call number. Advance even when no expression asks for time. -/
def index (s : StepClock α) : Nat := s.root.occurrence requestTag clockSite

/-- End one native call. Retain the expression cache through the next call. -/
def advance (s : StepClock α) : StepClock α :=
  { s with root := (s.root.allocate requestTag clockSite).2, current := none }

/-- Identity of the shared question if this call needs time. The
occurrence counts native calls, including those without a demand. -/
def question (s : StepClock α) : Request SqliteRequest Int :=
  ⟨⟨(s.root.allocate requestTag clockSite).1⟩, .clock⟩

/-- A validated source, for example the read function of a fixed environment. -/
abbrev Source := (q : Request SqliteRequest Int) → Option {x : Int // q.kind.permits x}

/-- Reuse the current reading or consult the source once. On a missing
input return its identity so the interpreter can report a coverage gap. -/
def demand (s : StepClock α) (source : Source) : Except RequestId (Int × StepClock α) :=
  match s.current with
  | some t => .ok (t.val, s)
  | none => match source s.question with
    | none => .error s.question.id
    | some t => .ok (t.val, { s with current := some t })

/-- Inspect an earlier once result before evaluating any of its arguments. -/
def lookup (s : StepClock α) (site : List Nat) : Option α := s.saved.lookup site

/-- Run a site only on its first evaluation. For example, a skipped
COALESCE operand first enters the cache when a later row needs it. -/
def once (s : StepClock α) (site : List Nat)
    (evaluate : StepClock α → Except RequestId (α × StepClock α)) :
    Except RequestId (α × StepClock α) :=
  match s.saved.lookup site with
  | some value => .ok (value, s)
  | none => match evaluate s with
    | .error id => .error id
    | .ok (value, t) => .ok (value, { t with saved := (site, value) :: t.saved })

/-- Evaluate a date function on its actual arguments. A time-independent
call uses the ordinary evaluator with a dummy clock. A call needing time
uses this step's reading, even if the date later fails to parse. -/
def date (s : StepClock α) (source : Source) (f : Resolved.DateFunction)
    (args : List Value) : Except RequestId (Value × StepClock α) :=
  if f.demands args then
    match s.demand source with
    | .error id => .error id
    | .ok (x, t) => .ok (f.value x args, t)
  else .ok (f.value 0 args, s)

end StepClock
end Belay.Sqlite.Model
