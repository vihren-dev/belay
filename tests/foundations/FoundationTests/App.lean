import BelayFoundations.App
import BelayFoundations.Contract

set_option doc.verso true

/-! A4. Exercise allocation through the public session operations, without
inspecting counters. An interpreter can see the names that requests receive. -/

namespace AppChecks
open BelayFoundations Exec

/-- A Boolean question per internal reservation. -/
abbrev Switch : Interface := ⟨Key, fun _ => Bool⟩
/-- Run a session against a numeric state with one error. -/
abbrev Action := Session.Command Switch Nat Unit

/-- Ask about a reserved key in the current world. -/
def bit (k : Key) : Program Switch Bool := Program.query k

/-- Force reservations backwards to distinguish sharing from allocation. -/
def pair (share : Bool) : Action (Bool × Bool) := do
  let a ← Session.reserve 0 0 bit
  let b ← if share then pure a else Session.reserve 0 0 bit
  let second ← Session.force b
  return (← Session.force a, second)

/-- Expose the return value and the final balance. -/
def result {A : Type} (p : Action A) (w : World Switch := fun _ => false) :
    Option (A × Nat) :=
  match Session.observe w p (Session.start 7 100) with
  | .value (.ok a, s) => some (a, s.state)
  | _ => none

/-! {name}`Session.reserve` and {name}`Session.force` must preserve the identity
of a shared decision. In reverse forcing order, separate reservations still
realize every Boolean pair while a shared one realizes only equal pairs. -/
example (w : World Switch) :
    result (pair true) w = some ((w (LowLevel.key 7 0 0 0), w (LowLevel.key 7 0 0 0)), 100) :=
  rfl
example (a b : Bool) :
    result (pair false) (fun k => if k.index = 0 then a else b) = some ((a,b),100) := rfl
#guard result (pair true) = some ((false,false),100)
#guard result (pair true) (fun _ => true) = some ((true,true),100)

/-- Expose which key the session supplies to an interpreter. -/
def nextKey : Action Key := do
  Session.force (← Session.reserve 1 2 Program.ret)

/-- Check that extending an event history preserves earlier session names. -/
def history : Program Switch (List Key × Key) := do
  let (.ok names, s) ← Session.lower ([1,2,3].mapM fun _ => nextKey) (Session.start 7 100)
    | .gap "unexpected failure in prefix"
  let (.ok k, _) ← Session.lower nextKey s | .gap "unexpected failure in suffix"
  return (names, k)

/-! {name}`Session.lower` must thread the successor supply through an appended
event without changing any names allocated in the first traversal. -/
#guard run (fun _ => false) history =
  .value ([0,1,2].map (fun i => LowLevel.key 7 i 1 2), LowLevel.key 7 3 1 2)

/-- Write before a modeled failure to distinguish catch from rollback. -/
def failWrite : Action Nat := do
  set 0
  throw ()

/-- Read the actual state passed to the error handler. -/
def recover (p : Action Nat) : Action Nat := tryCatch p fun _ => get

/-! Compare {name}`Session.atomic` with plain catch. Only an escaping error
restores the original balance, so the placement of {name}`recover` matters. -/
#guard result (recover failWrite) = some (0,0)
#guard result (recover (Session.atomic failWrite)) = some (100,100)
#guard result (Session.atomic (recover failWrite)) = some (0,0)

/-- Test that nested rollback restores balances but never reuses names. -/
def nested : Action Key := tryCatch (Session.atomic do
    set 50
    let _ ← nextKey
    let restored ← recover (Session.atomic do
      let _ ← nextKey
      failWrite)
    if restored = 50 then throw () else nextKey)
  fun _ => nextKey

/-! Nested {name}`Session.atomic` calls must roll back to 50 and then 100
without rewinding the two reservations. Even inside {name}`recover`, a gap
from {name}`Session.force` remains a gap. -/
#guard result nested = some (LowLevel.key 7 2 1 2,100)
example : Session.observe (fun _ => false) (recover (Session.atomic
    (Session.force (.gap "missing")))) (Session.start 7 100) = .gap "missing" := rfl
/-! {name}`Session.snapshot` retains the entry balance even after a live write. -/
#guard result (do
    let saved ← Session.snapshot 0 0 fun s _ => pure s
    set 0
    return (← Session.force saved, ← get)) = some ((100,0),0)

/-- Read times at logical input occurrences. -/
abbrev Clock : Interface := ⟨InputId, fun _ => Nat⟩
/-- Ask a world for one external reading. -/
def clock (id : InputId) : Program Clock Nat := Program.query id

/-- Make both internal work and the opening read optional. -/
def close (extra : Nat) (opening : Bool) : Session.Command Clock Unit Unit (Nat × Key) := do
  let _ ← (List.range extra).mapM fun _ => Session.reserve 0 0 Program.ret
  if opening then
    let _ ← Session.receive 1 0 2 clock
  let time ← Session.receive 1 1 2 clock
  let k ← Session.reserve 0 0 Program.ret
  return (time, ← Session.force k)

/-- Record two closing reads and the reservation between them. -/
def readings (c : World Clock) (extra : Nat) (opening : Bool) : End (Nat × Key × Nat) :=
  run c do
    let (.ok (t,k), s) ← Session.lower (close extra opening) (Session.start 7 ())
      | .gap "first read failed"
    let (.ok (u,_), _) ← Session.lower (close 0 false) s | .gap "second read failed"
    return (t,k,u)

/-! {name}`Session.receive` must preserve both logical clocks despite optional
reads and internal allocations. Only {name}`Session.reserve` advances the key. -/
example (c : World Clock) : readings c 0 false = .value
    (c (LowLevel.input 7 0 1 1 2), LowLevel.key 7 0 0 0, c (LowLevel.input 7 1 1 1 2)) := rfl
example (c : World Clock) : readings c 3 true = .value
    (c (LowLevel.input 7 0 1 1 2), LowLevel.key 7 3 0 0, c (LowLevel.input 7 1 1 1 2)) := rfl

/-- Test typed validation using external identities as questions. -/
def embed : Embedding InputId Clock := ⟨id, fun _ _ h => h⟩
/-- Check evidence for a fixed declared occurrence. -/
def valid (got : InputId) : Bool := (embed.validate (LowLevel.input 1 2 3 4 5) got 10).isSome

/-! {name}`Embedding.validate` accepts the expected occurrence and rejects a
change in any one of the scope, event, kind, slot or answer domain. -/
#guard valid (LowLevel.input 1 2 3 4 5)
#guard !(valid (LowLevel.input 0 2 3 4 5))
#guard !(valid (LowLevel.input 1 0 3 4 5))
#guard !(valid (LowLevel.input 1 2 0 4 5))
#guard !(valid (LowLevel.input 1 2 3 0 5))
#guard !(valid (LowLevel.input 1 2 3 4 0))

/-- A world supplies arbitrary internal numbers and an external clock. -/
abbrev Mixed : Interface := ⟨Sum Key InputId, fun _ => Nat⟩

/-- Only external clock answers belong to the context. Every clock function
extends to a valid world by setting internal choices to zero. -/
def context : Contract (World Mixed) (InputId → Nat) where
  environment w i := w (.inr i)
  allowed _ := True
  valid _ := True
  sound _ _ := trivial
  inhabited := ⟨fun _ => 0, trivial⟩
  extendsEnv clock _ := ⟨Sum.elim (fun _ => 0) clock, trivial, rfl⟩

/-- Certify the clock family without constraining internal decisions. -/
def externalClock : Contract.External context InputId (fun _ => Nat) :=
  Contract.External.ofQuestions context Sum.inr fun _ _ _ _ eq k => congrFun eq k

/-- The session consumes the certified closing read. -/
def closing : Session.Command Mixed Unit Unit Nat :=
  Session.receive 1 1 2 externalClock.request

/-- For any valid worlds with a shared external context, {name}`Session.receive`
in the closing event has the same outcome, regardless of differing internal numbers. -/
example (u v : World Mixed) (hu : context.valid u) (hv : context.valid v)
    (same : context.environment u = context.environment v) :
    Session.observe u closing (Session.start 7 ()) =
    Session.observe v closing (Session.start 7 ()) := by
  let k := LowLevel.input 7 0 1 1 2
  have eq := externalClock.coherent u v hu hv same k
  change End.value (u (.inr k)) = End.value (v (.inr k)) at eq
  have answer := End.value.inj eq
  exact congrArg (fun t => Session.observe (Sum.elim (fun _ => 0) (fun _ => t))
    closing (Session.start 7 ())) answer

/-- A request that reads an internal number cannot satisfy {name}`Contract.External.coherent`.
Choose two worlds with identical clocks and different internal numbers. -/
example (bad : Contract.External context InputId (fun _ => Nat))
    (readsInternal : ∀ i, bad.request i = Program.query (I := Mixed) (.inl (LowLevel.key 7 0 0 0))) :
    False := by
  let w (a : Nat) : World Mixed := Sum.elim (fun _ => a) (fun _ => 0)
  have impossible := bad.coherent (w 0) (w 1) trivial trivial rfl (LowLevel.input 7 0 1 1 2)
  rw [readsInternal] at impossible
  have contra : (0 : Nat) = 1 := End.value.inj impossible
  contradiction

end AppChecks
