import BelayFoundations.App

/-! A4. Exercise allocation through the public session operations, without
inspecting counters. An interpreter can see the names that requests receive. -/
set_option doc.verso true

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

-- Arbitrary worlds agree with themselves. Distinct indices realize every pair.
example (w : World Switch) :
    result (pair true) w = some ((w (LowLevel.key 7 0 0 0), w (LowLevel.key 7 0 0 0)), 100) :=
  rfl
example (a b : Bool) :
    result (pair false) (fun k => if k.index = 0 then a else b) = some ((a,b),100) := rfl
#guard result (pair true) = some ((false,false),100)
#guard result (pair true) (fun _ => true) = some ((true,true),100)

/-- Expose which key the session supplies to an interpreter. -/
def name : Action Key := do
  Session.force (← Session.reserve 1 2 Program.ret)

/-- Check that extending an event history preserves earlier session names. -/
def history : Program Switch (List Key × Key) := do
  let (.ok names, s) ← Session.lower ([1,2,3].mapM fun _ => name) (Session.start 7 100)
    | .gap "unexpected failure in prefix"
  let (.ok k, _) ← Session.lower name s | .gap "unexpected failure in suffix"
  return (names, k)

#guard run (fun _ => false) history =
  .value ([0,1,2].map (fun i => LowLevel.key 7 i 1 2), LowLevel.key 7 3 1 2)

/-- Write before a modeled failure to distinguish catch from rollback. -/
def failWrite : Action Nat := do
  set 0
  throw ()

/-- Read the actual state passed to the error handler. -/
def recover (p : Action Nat) : Action Nat := tryCatch p fun _ => get

-- Compare plain catch, catch after rollback and recovery within a transaction.
#guard result (recover failWrite) = some (0,0)
#guard result (recover (Session.atomic failWrite)) = some (100,100)
#guard result (Session.atomic (recover failWrite)) = some (0,0)

-- The inner transaction rolls back to 50. Its caller then fails and rolls
-- back to 100. Neither transaction can rewind a reserved name.
/-- Test that nested rollback restores balances but never reuses names. -/
def nested : Action Key := tryCatch (Session.atomic do
    set 50
    let _ ← name
    let restored ← recover (Session.atomic do
      let _ ← name
      failWrite)
    if restored = 50 then throw () else name)
  fun _ => name

#guard result nested = some (LowLevel.key 7 2 1 2,100)
-- Transactions and handlers must both propagate modeling gaps.
example : Session.observe (fun _ => false) (recover (Session.atomic
    (Session.force (.gap "missing")))) (Session.start 7 100) = .gap "missing" := rfl
-- A snapshot retains the entry balance even after a live write.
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

-- The two clocks stay tied to logical events, regardless of optional reads
-- or internal allocations. Only the internal reservations advance the key.
example (c : World Clock) : readings c 0 false = .value
    (c (LowLevel.input 7 0 1 1 2), LowLevel.key 7 0 0 0, c (LowLevel.input 7 1 1 1 2)) := rfl
example (c : World Clock) : readings c 3 true = .value
    (c (LowLevel.input 7 0 1 1 2), LowLevel.key 7 3 0 0, c (LowLevel.input 7 1 1 1 2)) := rfl

-- The typed boundary checks scope, event, kind, slot and answer domain.
/-- Test typed validation using external identities as questions. -/
def embed : Embedding InputId Clock := ⟨id, fun _ _ h => h⟩
/-- Check evidence for a fixed declared occurrence. -/
def valid (got : InputId) : Bool := (embed.validate (LowLevel.input 1 2 3 4 5) got 10).isSome
#guard valid (LowLevel.input 1 2 3 4 5)
#guard !(valid (LowLevel.input 0 2 3 4 5))
#guard !(valid (LowLevel.input 1 0 3 4 5))
#guard !(valid (LowLevel.input 1 2 0 4 5))
#guard !(valid (LowLevel.input 1 2 3 0 5))
#guard !(valid (LowLevel.input 1 2 3 4 0))

end AppChecks
