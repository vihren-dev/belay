import BelayFoundations.Automation
import FoundationTests.AppWarehouse

set_option doc.verso true

/-! Use scoped automation to prove the same conservation result as the independent manual proof. -/
namespace Warehouse
open BelayFoundations Exec Application
open scoped Application Application.Laws

/-- For all inputs the warehouse succeeds with one reply per request and unchanged total. Use {tactic}`verifyTraversal` to name the step binders.
After case analysis, {tactic}`checkSteps` reconstructs each successful reply. -/
theorem conservation_auto (w : World Approval) (rs : List Request) (s : Stock) (n : Nat) :
    ∃ answers t m, observe w (rs.mapM handle) s n = .success answers t m ∧
      answers.length = rs.length ∧ t.total = s.total := by
  verifyTraversal Stock.total with r a i
  -- `checkSteps` does not read the local context, so each case passes its own facts.
  cases r with
  | reserve amount =>
    by_cases short : a.available < amount <;> cases decision : w (LowLevel.key 0 i 0 0) <;>
      checkSteps [handle, perform, moveToReserved, fresh, approval, Stock.total, short,
        decision]
  | release amount =>
    by_cases short : a.reserved < amount <;>
      checkSteps [handle, perform, moveToAvailable, Stock.total, short]
  | available => checkSteps [handle, perform]

end Warehouse
