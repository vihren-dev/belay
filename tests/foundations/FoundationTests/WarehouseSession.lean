import BelayFoundations.App
import BelayFoundations.Replay

set_option doc.verso true

/-! A9 compares incremental replay against an independent oracle over both
client handlers. A genuinely lost reply places no constraint on the outcome. -/
namespace ClientSession
open BelayFoundations Exec Application Search

variable {I : Interface} {S E Q R V : Type}

/-- One request as a client saw it. {name}`none` records that the reply was lost. -/
structure Event (Q R : Type) where
  /-- The attempted operation. -/
  request : Q
  /-- The observed reply when available. -/
  seen : Option R

/-- A lost reply is compatible with every modeled reply. A known successful reply excludes an escaped error. -/
def Event.accepts [DecidableEq R] (e : Event Q R) : Except E R → Bool
  | .ok r => e.seen.all fun s => decide (s = r)
  | .error _ => e.seen.isNone

variable [DecidableEq R]

/-- The replay step of an event, from the client's only handler. -/
def next (handle : Q → App I S E R) (e : Event Q R) : S × Nat → Program I (Option (S × Nat)) :=
  Application.event (handle e.request) e.accepts

/-- {name}`Interactive.batch` for the client's handler. -/
abbrev batch (handle : Q → App I S E R) (p : Program I (Option (S × Nat)))
    (events : List (Event Q R)) : Program I (Option (S × Nat)) :=
  Interactive.batch (next handle) p events

/-- {name}`Interactive.replay` for the client's handler. -/
abbrev replay {ok : World I → Prop} (f : Finder ok) (handle : Q → App I S E R)
    (s : Work ok (Option (S × Nat))) (events : List (Event Q R × Nat)) :
    Work ok (Option (S × Nat)) :=
  Interactive.replay f (next handle) s events

/-- Direct execution in one world. It uses the lowered handler directly, independently of the replay and search algorithms. -/
def direct (handle : Q → App I S E R) (w : World I) :
    S × Nat → List (Event Q R) → End (Option (S × Nat))
  | state, [] => .value (some state)
  | (s, n), e :: es =>
    match run w (lower (handle e.request) s n) with
    | .gap why => .gap why
    | .value ((reply, t), m) =>
      if e.accepts reply then direct handle w (t, m) es else .value none

/-- Keep a matching successor as the client can see it in this world. -/
def observed (view : World I → S × Nat → V) (w : World I) : End (Option (S × Nat)) → Option V
  | .value (some s) => some (view w s)
  | .value none => none
  | .gap _ => none

/-- Reference table: numbered worlds, each with its successor. -/
def enumerate (handle : Q → App I S E R) (view : World I → S × Nat → V)
    (worlds : List (World I)) (s : S × Nat) (events : List (Event Q R)) : List (Nat × V) :=
  worlds.zipIdx.flatMap fun (w, i) =>
    (observed view w (direct handle w s events)).toList.map fun v => (i, v)

/-- Compare every prefix with direct enumeration. The checkpoint is interrupted after {name}`budget`
nodes at every event, compared as it is, and then a copy is finished and compared again. -/
def checkPrefixes [∀ q, DecidableEq (I.A q)] [DecidableEq V] (handle : Q → App I S E R)
    (view : World I → S × Nat → V) (w : World I) (ws : List (World I)) (s : S × Nat)
    (events : List (Event Q R)) (budget : Nat) : Bool :=
  let f := Search.bounded (w :: ws) 64 64
  (List.range (events.length + 1)).all fun k =>
    let part := events.take k
    let checkpoint := replay f handle (beginFinite w ws (.ret (some s)))
      (part.map fun e => (e, budget))
    let complete := advance f 1000 checkpoint
    let expected := enumerate handle view (w :: ws) s part
    decide (Interactive.associations view (w :: ws) checkpoint = expected) &&
      Interactive.finished complete && decide (complete.done.length ≤ 64) &&
      decide (Interactive.associations view (w :: ws) complete = expected)

end ClientSession

namespace ClientSession
open BelayFoundations Exec Application

/-- An uncaught modeled error has a successor. Only a seen successful reply excludes it. -/
private def failed (_ : Unit) : App ⟨Unit, fun _ => Unit⟩ Nat Unit Bool := do
  set 5
  throw ()

example : run (fun _ => ()) (next failed ⟨(),none⟩ (0,0)) = .value (some (5,0)) := rfl
example : run (fun _ => ()) (next failed ⟨(),some true⟩ (0,0)) = .value none := rfl
end ClientSession
