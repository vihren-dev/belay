import BelayFoundations.Scope
import BelayFoundations.Checkpoint
import BelayFoundations.Observation

set_option doc.verso true

/-! Check {name}`BelayFoundations.Supply` across segment boundaries in
{name}`BelayFoundations.Resumption.thread` and
{name}`BelayFoundations.Resumption.Schedule.interleave`. Changing dispatch
order must preserve each worker's names. Check that
{name}`BelayFoundations.Resumption.protect` keeps an earlier event on a gap. -/

namespace FoundationTests.Scoped
open BelayFoundations Exec Resumption Resumption.Schedule

/-- A worker asks for a fresh bit without allocating an address itself. -/
abbrev Requests : Interface := ⟨Unit, fun _ => Bool⟩
/-- Each named bit belongs to a session, event, task and reservation. -/
abbrev Named : Interface := ⟨Address, fun _ => Bool⟩
/-- Embed addresses without losing any of their fields. -/
def names : Embedding Address Named := ⟨id,fun _ _ h => h⟩
/-- The stateful implementation allocates exactly once per operation. -/
def draw (_ : Requests.Q) : StateT Supply (Program Named) Bool :=
  Supply.fresh names 0 0 fun _ => id

/-- Emit a bit and yield. The recursive continuation is the next cursor step. -/
def worker : Move Requests Bool Unit Unit := fun _ =>
  .ask () fun b => .ret (.inr (some b,()))

/-- Both workers yield forever. Carry the advanced supply between pulls
so that the four-dispatch test can check two successive draws per worker. -/
def workerStep : Move Named Bool Supply Unit := fun s => do
  match ← thread draw worker ((),s) with
  | .inl _ => pure (.inl ())
  | .inr (b,_,t) => pure (.inr (b,t))

/-- The two children have opposite first bits and alternate on later draws. -/
def bits : World Named := fun a => (a.lineage.headD 0 + a.key.index) % 2 == 0
/-- Launch both workers before choosing a scheduling order. -/
def launch : Pair Supply Supply :=
  let (l,s) := Supply.fork (Supply.start 7 0)
  both l (Supply.fork s).1

/-- Execute four dispatches and observe just the emissions. -/
def play (first : Bool) : End (List Bool) :=
  run bits <| (drive (interleave (fun n => .ret ((n % 2 == 0) == first))
    workerStep workerStep) 4 launch).bind fun out => .ret out.1

/- The scheduler can swap emission order. Each worker still emits its own
two successive values. Compute both actual four-step runs. -/
#guard
    play true == .value [true,false,false,true] &&
    play false == .value [false,true,true,false]

/-- Taking two slices retains the original request tree, including identities.
Specialize {name}`thread_drive` and {name}`checkpoint` to an unbounded worker. -/
theorem split (n m : Nat) (s : Supply) :
    (interpret (stateImpl draw) (drive worker (n+m) ()) s).bind
      (fun out => .ret (attach out)) =
    (drive (thread draw worker) n ((),s)).bind fun
      | (xs,.inl a) => .ret (xs,.inl a)
      | (xs,.inr t) => (drive (thread draw worker) m t).bind fun out =>
          .ret (xs ++ out.1,out.2) := by
  rw [← thread_drive, checkpoint]
  congr 1
  funext x
  rcases x with ⟨_,_|_⟩ <;> rfl

/-- Reserve a batch in the current event without forcing any requests. -/
def batch : Nat → Session.Command Named Nat Unit Unit
  | 0 => pure ()
  | n+1 => do
    let _ ← Session.reserve 0 0 (fun _ => Program.ret (I := Named) ())
    batch n

/-- Abort a variable-length event after changing application state.
An escaping error rolls back that state. -/
def failed (n : Nat) : Session.Command Named Nat Unit Unit := Session.atomic do
  set 42
  batch n
  throw ()

/-- Obtain the next event's first address after a failed event, even when
the application discards the rejection. -/
def after (n : Nat) : Program Named (Nat × Address) := do
  let (_,s) ← Session.lower (failed n) (Session.start 7 0)
  pure (s.state, (Supply.reserve 0 0 (Supply.forSession s)).1)

/- Zero and three reservations before rollback give the same next address.
Its event advances and the user state returns to zero. Run both paths. -/
#guard [0,3].all fun n =>
  decide (run bits (after n) = .value (0,(Supply.reserve 0 0 (Supply.start 7 1)).1))

/-- A cursor emits before reaching a missing rule at the next segment. -/
def failing : Move Named Nat Bool Unit
  | false => .ret (.inr (some 7,true))
  | true => .gap "unsupported"

/-- The first cut is pending. The second reports the gap after the event.
Both the recorded trace and the protected driver retain that event. -/
theorem later_gap :
    Obs.record bits 1 ((Resumption.unfold failing false).cut 1) = .more (some 7) .waiting ∧
    Obs.record bits 2 ((Resumption.unfold failing false).cut 2) =
      .more (some 7) (.gap "unsupported") ∧
    run bits (drive (protect failing) 2 false) = .value ([7],.inl (.gap "unsupported")) :=
  ⟨rfl,rfl,rfl⟩

end FoundationTests.Scoped
