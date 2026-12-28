import BelayFoundations.App

set_option doc.verso true

/-! A4 and A7 use the same {name}`BelayFoundations.Application.App` handler for
execution and proofs. Each decision belongs to an isolated run at root zero. -/
namespace Warehouse
open BelayFoundations Exec Application

/-- Each approval question has its own identity and a yes/no answer. -/
abbrev Approval : Interface := ⟨Key, fun _ => Bool⟩

/-- The approval question. -/
def approval (key : Key) : Program Approval Bool := Program.query (I := Approval) key

/-- Two compartments whose total must be conserved. -/
structure Stock where
  /-- Units ready to reserve. -/
  available : Nat
  /-- Units committed to orders. -/
  reserved : Nat
  deriving DecidableEq, Repr

/-- Count all stock, including units held for orders. -/
def Stock.total (s : Stock) : Nat := s.available + s.reserved

/-- Business errors, both recoverable by the handler. -/
inductive Rejection where
  /-- The source compartment lacks stock. -/
  | insufficient
  /-- The external reviewer refused approval. -/
  | declined
  deriving DecidableEq, Repr

/-- A write or a read against the shared stock. -/
inductive Request where
  /-- Move units into the reserved compartment if approved. -/
  | reserve (amount : Nat)
  /-- Return units to available stock. -/
  | release (amount : Nat)
  /-- Read the count of unreserved units. -/
  | available
  deriving DecidableEq, Repr

/-- Modeled replies include refusals. -/
inductive Answer where
  /-- The move completed. -/
  | accepted
  /-- The move failed with the given business error. -/
  | rejected (why : Rejection)
  /-- The count observed by a read. -/
  | count (n : Nat)
  deriving DecidableEq, Repr

/-- Warehouse transactions with shared approval decisions. -/
abbrev Command := App Approval Stock Rejection

/-- Debit, ask for approval, then credit. Without a rollback a refusal would lose the debit. -/
def moveToReserved (amount : Nat) : Command Unit := do
  let entry ← get
  if entry.available < amount then
    throw .insufficient
  else
    set { entry with available := entry.available - amount }
    let decision ← fresh 0 0 0 approval
    if ← force decision then
      modify fun s => { s with reserved := s.reserved + amount }
    else
      throw .declined

/-- Release stock if the reservation covers the requested amount. -/
def moveToAvailable (amount : Nat) : Command Unit := do
  let entry ← get
  if entry.reserved < amount then
    throw .insufficient
  else
    set (Stock.mk (entry.available + amount) (entry.reserved - amount))

/-- Wrap writes in transactions. Reads need no rollback. -/
def perform : Request → Command Answer
  | .reserve amount => do atomic (moveToReserved amount); pure .accepted
  | .release amount => do atomic (moveToAvailable amount); pure .accepted
  | .available => do pure (.count (← get).available)

/-- The handler. A failure is rolled back first and then becomes an ordinary answer. -/
def handle (r : Request) : Command Answer :=
  tryCatch (perform r) fun e => pure (.rejected e)

/-- A deliberately wrong handler that catches the refusal but does not roll back. -/
def leakyReserve (amount : Nat) : Command Answer :=
  tryCatch (do moveToReserved amount; pure .accepted) fun e => pure (.rejected e)

/-! Compare {name}`handle` and {name}`leakyReserve` after the same refusal.
{name}`Application.observe` and {name}`Application.describe` must distinguish
a caught refusal, an escaping error and a gap. Both refusal handlers consume
one decision, but only the transactional handler restores the debit. -/
example : observe (fun _ => false) (handle (.reserve 2)) ⟨3,0⟩ 4 =
    .success (.rejected .declined) ⟨3,0⟩ 5 := rfl
example : observe (fun _ => false) (leakyReserve 2) ⟨3,0⟩ 4 =
    .success (.rejected .declined) ⟨1,0⟩ 5 := rfl
example : observe (fun _ => false) (moveToReserved 2) ⟨3,0⟩ 4 =
    .failure .declined ⟨1,0⟩ 5 := rfl
example : observe (fun _ => false) (force (.gap "unknown") : Command Unit) ⟨3,0⟩ 4 =
    .gap "unknown" := rfl

/-- Accept only observed successful reservations in {name}`Application.event`. -/
def accepted : Except Rejection Answer → Bool
  | .ok .accepted => true
  | _ => false

/-! {name}`Application.event` retains both successor components for matching
replies and discards a mismatch. A policy accepting a lost reply preserves
the successor even for an escaping error. A gap bypasses the policy. -/
example : run (fun _ => true) (event (handle (.reserve 2)) accepted (⟨3,0⟩,4)) =
    .value (some (⟨1,2⟩,5)) := rfl
example : run (fun _ => false) (event (handle (.reserve 2)) accepted (⟨3,0⟩,4)) =
    .value none := rfl
example : run (fun _ => false) (event (moveToReserved 2) (fun _ => true) (⟨3,0⟩,4)) =
    .value (some (⟨1,0⟩,5)) := rfl
example : run (fun _ => false)
    (event (force (.gap "unknown") : Command Answer) accepted (⟨3,0⟩,4)) = .gap "unknown" := rfl

end Warehouse
