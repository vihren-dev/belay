import FoundationTests.WarehouseChecks

set_option doc.verso true

/-! A9. Separate the event clock from the approval supply and check
that an incomplete sample of approvals cannot justify exclusion. -/
namespace Warehouse.Clock
open BelayFoundations Exec Application

/-- Distinguish the handler's internal questions from the interaction clock. -/
abbrev Mixed : Interface := ⟨Sum Key InputId, fun _ => Bool⟩

/-- Lift the unchanged warehouse handler into a world with external clocks. -/
def liftApprovals {A : Type} : Program Approval A → Program Mixed A
  | .ret a => .ret a
  | .gap why => .gap why
  | .ask k next => .ask (.inl k) fun a => liftApprovals (next a)

/-- The clock family admits exactly two readings, encoded as a Boolean. -/
def clocks : Embedding InputId Mixed := ⟨Sum.inr, fun _ _ h => Sum.inr.inj h⟩

/-- After two lost replies the next logical event is the third. -/
def closing := LowLevel.input 0 3 1 0 2

/-- Decode the external clock independently of the final allocation count. -/
def readTime : App Mixed Stock Rejection Nat := do
  let high ← receive closing clocks.request
  return if high then 11 else 10

/-- Both branches lose the two replies and read the same event clock. -/
def test : Program Mixed ((Except Rejection Nat × Stock) × Nat) := do
  let ((_, s), n) ← liftApprovals
    (lower ([Request.reserve 2, .reserve 2].mapM handle) opening.1 opening.2)
  lower readTime s n

/-- Only internal approvals differ. The second and third clocks disagree. -/
def scenario (approve : Bool) : World Mixed
  | .inl _ => approve
  | .inr id => decide (id.event = 2)

-- Approval makes the second request too large, so only one identity is consumed.
-- Refusal permits the second attempt. Both branches read 10 at event three.
example : run (scenario true) test = .value ((.ok 10, ⟨1,2⟩),1) := rfl
example : run (scenario false) test = .value ((.ok 10, ⟨3,0⟩),2) := rfl

/-- In every world where the third clock reads low, the handler reads ten
for every stock and supply, changing neither. Apply the public receive law. -/
theorem event_evidence (w : World Mixed) (s : Stock) (n : Nat)
    (h : w (.inr closing) = false) :
    observe w readTime s n = .success 10 s n := by
  open scoped Application.Laws in
    simp [readTime, clocks, Embedding.request, h]

/-- The prior fixes the third clock to ten. -/
def prior : Hist Mixed := [⟨.inr closing, false⟩]

/-- Import external evidence only after checking the event identity, then
recheck support on both original paths. -/
def addReading (id : InputId) (high : Bool) :=
  Search.restrict test prior (clocks.validate closing id high)
    (Search.restrictFinite [scenario true, scenario false])

-- The wrong slot leaves the prior intact, even though its answer has the right type.
example : addReading (LowLevel.input 0 3 1 1 2) true = .malformed := rfl
example : (addReading (LowLevel.input 0 3 1 1 2) true).history = prior := rfl

-- The proper slot is accepted, but the high reading contradicts the low one.
example : (match addReading closing true with
  | .accepted _ (.inconsistent _) => True
  | _ => False) := by exact True.intro
#guard (addReading closing false).restart?.isSome
#guard (addReading closing true).restart?.isNone

end Warehouse.Clock

namespace Warehouse
open BelayFoundations Exec Application

/-- Every assignment is permitted under independent approvals. -/
def independent : Contract (World Approval) Unit :=
  Contract.internal (fun _ => True) ⟨approveAll, trivial⟩

/-- Ask for three units separately to demand a third decision. -/
def three := lower ([Request.reserve 1, .reserve 1, .reserve 1].mapM handle) opening.1 opening.2

/-- A world approving all requests witnesses three successes and zero remaining
units under the original independent contract. -/
theorem empty_possible : Possibly independent.valid three
    (fun r => r = ((.ok [.accepted,.accepted,.accepted],⟨0,3⟩),3)) :=
  ⟨fun _ => true, trivial, _, rfl, rfl⟩

/-- Every sample omits the third approval and therefore fails to cover this
witness. Check each sample against the actual handler. -/
example (w : World Approval) (h : w ∈ worlds) :
    run w three ≠ .value ((.ok [.accepted,.accepted,.accepted],⟨0,3⟩),3) := by
  simp only [worlds, otherWorlds, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> intro bad <;> cases bad

/-- Sampling two decisions leaves the full independent contract unresolved.
The root stays parked instead of becoming a negative conclusion. -/
def incomplete :=
  Search.advance (Search.unavailable (ok := independent.valid) "sample only") 1000
    (Search.start three [] ⟨approveAll, trivial, by simp [Agrees]⟩)

#guard incomplete.blocked.length = 1 && incomplete.done.isEmpty && !Interactive.finished incomplete

end Warehouse
