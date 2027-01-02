import FoundationTests.WarehouseSession
import FoundationTests.LawsWarehouse

set_option doc.verso true

/-! Warehouse fixtures for the original replay checks and their negative controls. -/
namespace Warehouse
open BelayFoundations Exec Application Search Interactive

/-- A world that answers by identity. The first two decisions vary, later ones are refusals. -/
def decisions (first second : Bool) : World Approval := fun key =>
  match key.index with
  | 0 => first
  | 1 => second
  | _ => false

/-- Approve the first two requests in this sample. -/
def approveAll : World Approval := decisions true true
/-- Sample the other three assignments to the first two decisions. -/
def otherWorlds : List (World Approval) :=
  [decisions true false, decisions false true, decisions false false]
/-- The finite replay domain covers two independent decisions. -/
def worlds : List (World Approval) := approveAll :: otherWorlds

/-- Start with three available units and no reservations. -/
def opening : Stock × Nat := (⟨3, 0⟩, 0)

/-! # False claims -/

/-- What a run of the handler from the opening state returns. -/
abbrev Result := (Except Rejection Answer × Stock) × Nat

/-- The handler returned a successful acceptance. -/
def wasAccepted (r : Result) : Prop := r.1.1 = .ok .accepted

/-- Not every world accepts the first reservation, even when stock is sufficient. Exhibit the refusing world. -/
theorem always_accepted_is_false :
    ¬ Always (fun _ => True) (lower (handle (.reserve 2)) ⟨3, 0⟩) wasAccepted := by
  intro claim
  obtain ⟨r, eq, accepted⟩ := claim (decisions false false) trivial
  have actual : run (decisions false false) (lower (handle (.reserve 2)) ⟨3, 0⟩) =
      .value ((.ok (.rejected .declined), ⟨3, 0⟩), 1) := rfl
  cases actual.symm.trans eq
  cases accepted

/-- Some world violates conservation for the handler without rollback. The refused debit is lost. -/
theorem leaky_conservation_is_false :
    ¬ ∀ w, ∃ a t m, observe w (leakyReserve 2) ⟨3, 0⟩ 0 = .success a t m ∧
      t.total = Stock.total ⟨3, 0⟩ := by
  intro claim
  obtain ⟨a, t, m, eq, total⟩ := claim (decisions false false)
  have actual : observe (decisions false false) (leakyReserve 2) ⟨3, 0⟩ 0 =
      .success (.rejected .declined) ⟨1, 0⟩ 1 := rfl
  cases actual.symm.trans eq
  cases total

/-- Collect only declined approvals and their decisions. A shortage
or an escaped error cannot serve as a witness to an external refusal. -/
def refusals : List (List Bool × Stock × Nat) :=
  (advance (bounded worlds 64 64) 1000
    (beginFinite approveAll otherWorlds (lower (handle (.reserve 2)) ⟨3, 0⟩))).done.filterMap
      fun t => match t.body with
        | .value ((.ok (.rejected .declined), s), n) => some (t.hist.map (·.2), s, n)
        | .value ((.ok (.rejected .insufficient), _), _)
        | .value ((.ok .accepted, _), _)
        | .value ((.ok (.count _), _), _)
        | .value ((.error _, _), _)
        | .gap _ => none

/-- Run a whole list at the opening balance in one fixed world. -/
def execute (w : World Approval) (rs : List Request) :=
  run w (lower (rs.mapM handle) opening.1 opening.2)

/-! # The protocol history -/

/-- A request with an optional observed reply. -/
abbrev Event := ClientSession.Event Request Answer

/-- Reserve two with a lost reply. Then read 1, and then 3, with no write in between. -/
def protocol : List Event :=
  [⟨.reserve 2, none⟩, ⟨.available, some (.count 1)⟩, ⟨.available, some (.count 3)⟩]

/-- Two uncertain decisions, a release and rejected requests in one history. -/
def longer : List Event :=
  [⟨.reserve 2, none⟩, ⟨.reserve 1, none⟩, ⟨.release 1, none⟩,
    ⟨.available, some (.count 3)⟩, ⟨.reserve 9, some (.rejected .insufficient)⟩]

/-- Observe the stock and successor identity in each matching world. -/
def view (_ : World Approval) (s : Stock × Nat) : Stock × Nat := s

/-- Replay with an interruption budget for each event, and then finish. -/
def compatible (events : List (Event × Nat)) : List Stock :=
  let f := bounded worlds 64 64
  let s := advance f 1000 (ClientSession.replay f handle
    (beginFinite approveAll otherWorlds (.ret (some opening))) events)
  ((Interactive.associations view worlds s).map (·.2.1)).eraseDups

/-- Negative control using a handler that does not roll back a refused reservation. -/
def leakyHandle : Request → Command Answer
  | .reserve amount => leakyReserve amount
  | r => handle r

/-- The first event stopped after one node. Work must really remain before the append. -/
def interrupted :=
  ClientSession.replay (bounded worlds 64 64) handle
    (beginFinite approveAll otherWorlds (.ret (some opening))) [(⟨.reserve 2, none⟩, 1)]

/-- For any events and budgets, any inhabited list of worlds and every opening state, replay exactly represents batch execution. Apply the public replay theorem. -/
theorem replay_is_batch (w : World Approval) (ws : List (World Approval)) (s : Stock × Nat)
    (events : List (Event × Nat)) :
    Exact (ClientSession.replay (bounded (w :: ws) 64 64) handle
        (beginFinite w ws (.ret (some s))) events)
      (ClientSession.batch handle (.ret (some s)) (events.map (·.1))) :=
  Interactive.replay_exact _ (ClientSession.next handle) _ (Interactive.start_exact _ _)

end Warehouse
