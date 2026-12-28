import BelayFoundations.Laws.Loop
import FoundationTests.AppWarehouse

set_option doc.verso true

/-! Prove conservation using the scoped Application.Laws equations and
{name}`BelayFoundations.Application.mapM_trace`, independently of automation. -/
namespace Warehouse
open BelayFoundations Exec Application
open scoped Application.Laws

/-- The Application.Laws scope must apply {name}`run_query` at a concrete Boolean answer type. -/
example (w : World Approval) (key : Key) :
    run w (Program.query (I := Approval) key : Program Approval Bool) = .value (w key) := by
  simp

/-- {name}`run_query` must also suffice without any other simplification rules. -/
example (w : World Approval) (key : Key) :
    run w (Program.query (I := Approval) key : Program Approval Bool) = .value (w key) := by
  simp only [run_query]

/-- In every world an approval returns the answer assigned to its key. -/
theorem run_approval (w : World Approval) (key : Key) :
    run w (approval key) = .value (w key) := by
  simp [approval]

/-- {name}`handle` restores stock on refusal and still consumes the identity. -/
theorem reserve_declined (w : World Approval) (s : Stock) (n amount : Nat)
    (enough : amount ≤ s.available) (no : w (LowLevel.key 0 n 0 0) = false) :
    observe w (handle (.reserve amount)) s n = .success (.rejected .declined) s (n + 1) := by
  have h : ¬ s.available < amount := by omega
  simp [handle, perform, moveToReserved, fresh, approval, h, no]

/-- {name}`handle` moves the approved amount and consumes one identity. -/
theorem reserve_approved (w : World Approval) (s : Stock) (n amount : Nat)
    (enough : amount ≤ s.available) (yes : w (LowLevel.key 0 n 0 0) = true) :
    observe w (handle (.reserve amount)) s n =
      .success .accepted ⟨s.available - amount, s.reserved + amount⟩ (n + 1) := by
  have h : ¬ s.available < amount := by omega
  simp [handle, perform, moveToReserved, fresh, approval, h, yes]

/-- {name}`handle` rejects insufficient stock before asking any question. -/
theorem reserve_insufficient (w : World Approval) (s : Stock) (n amount : Nat)
    (short : s.available < amount) :
    observe w (handle (.reserve amount)) s n = .success (.rejected .insufficient) s n := by
  simp [handle, perform, moveToReserved, short]

/-- The successor has the same total as the initial stock. -/
def Conserves : Step Request Answer Stock := fun _ s _ _ t _ => t.total = s.total

/-- Every request in any world, stock and supply returns an answer and preserves
the total. Prove {name}`Implements` by splitting on command,
then available stock and approval where needed. -/
theorem handle_conserves (w : World Approval) : Implements w handle Conserves := by
  intro r s n
  cases r with
  | reserve amount =>
    by_cases short : s.available < amount
    · exact ⟨_, _, _, reserve_insufficient w s n amount short, rfl⟩
    · have enough : amount ≤ s.available := by omega
      cases h : w (LowLevel.key 0 n 0 0) with
      | true =>
        refine ⟨_, _, _, reserve_approved w s n amount enough h, ?_⟩
        simp only [Conserves, Stock.total]
        omega
      | false => exact ⟨_, _, _, reserve_declined w s n amount enough h, rfl⟩
  | release amount =>
    by_cases short : s.reserved < amount
    · refine ⟨.rejected .insufficient, s, n, ?_, rfl⟩
      simp [handle, perform, moveToAvailable, short]
    · refine ⟨.accepted, ⟨s.available + amount, s.reserved - amount⟩, n, ?_, ?_⟩
      · simp [handle, perform, moveToAvailable, short]
      · simp only [Conserves, Stock.total]
        omega
  | available =>
    refine ⟨.count s.available, s, n, ?_, rfl⟩
    simp [handle, perform]

/-- For every list, initial balance, supply and world, traversal succeeds with one reply per request and equal total stock. Apply {name}`mapM_trace` to the single-step contract
and {name}`Trace.preserves` to transport equality of totals. -/
theorem conservation (w : World Approval) (rs : List Request) (s : Stock) (n : Nat) :
    ∃ answers t m, observe w (rs.mapM handle) s n = .success answers t m ∧
      answers.length = rs.length ∧ t.total = s.total := by
  obtain ⟨answers, t, m, run, trace⟩ := mapM_trace (handle_conserves w) rs s n
  exact ⟨answers, t, m, run, trace.length,
    trace.preserves (fun u _ => u.total = s.total) (fun _ _ _ _ _ _ h e => h.trans e) rfl⟩

end Warehouse
