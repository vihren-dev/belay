import FoundationTests.WarehouseChecks
import FoundationTests.CardChecks

set_option doc.verso true

/-! The 30 original end-to-end checks for the two handlers and incremental replay.
The prefix checks compare every world and successor against independent direct
execution before and after each interrupted checkpoint completes. -/

open BelayFoundations Exec Application Search Interactive
namespace Warehouse
local instance {E A : Type} [DecidableEq E] [DecidableEq A] : DecidableEq (Except E A) :=
  fun a b => by cases a <;> cases b <;> simp <;> infer_instance

-- Rollback must restore the balance and advance the decision identity.
#guard refusals = [([false], ⟨3, 0⟩, 1)]
#guard execute (decisions false true) [.reserve 2] =
  .value ((.ok [.rejected .declined], ⟨3, 0⟩), 1)
#guard execute (decisions false true) [.reserve 2, .reserve 2] =
  .value ((.ok [.rejected .declined, .accepted], ⟨1, 2⟩), 2)
#guard execute approveAll [.reserve 4] = .value ((.ok [.rejected .insufficient], ⟨3, 0⟩), 0)
#guard execute approveAll [.reserve 2, .release 1, .available] =
  .value ((.ok [.accepted, .accepted, .count 2], ⟨2, 1⟩), 1)
-- A lost reserve preserves both outcomes until a later observation disambiguates them.
#guard compatible ((protocol.take 1).map (·, 1000)) = [⟨1, 2⟩, ⟨3, 0⟩]
#guard compatible ((protocol.take 2).map (·, 1000)) = [⟨1, 2⟩]
#guard compatible ((protocol.take 3).map (·, 1000)) = []
#guard (List.range 13).all fun budget =>
  ClientSession.checkPrefixes handle view approveAll otherWorlds opening protocol budget
#guard (List.range 13).all fun budget =>
  ClientSession.checkPrefixes handle view approveAll otherWorlds opening longer budget
-- Removing rollback must expose the two leaky executions.
#guard ClientSession.enumerate handle view worlds opening (protocol.take 1) =
  [(0, ⟨1, 2⟩, 1), (1, ⟨1, 2⟩, 1), (2, ⟨3, 0⟩, 1), (3, ⟨3, 0⟩, 1)]
#guard Interactive.associations view worlds (advance (bounded worlds 64 64) 1000
    (ClientSession.replay (bounded worlds 64 64) leakyHandle
      (beginFinite approveAll otherWorlds (.ret (some opening)))
      ((protocol.take 1).map (·, 0)))) =
  [(0, ⟨1, 2⟩, 1), (1, ⟨1, 2⟩, 1), (2, ⟨1, 0⟩, 1), (3, ⟨1, 0⟩, 1)]
-- A single node leaves unresolved work that can survive an append.
#guard !Interactive.finished interrupted
#guard interrupted.done.isEmpty
#guard compatible [(⟨.reserve 2, none⟩, 1), (⟨.available, some (.count 1)⟩, 1)] = [⟨1, 2⟩]
end Warehouse

namespace Cards
-- The ACB order refutes the claim that B always follows A.
#guard counterexamples = [[[.a, .c, .b]]]
#guard orders.length = 6 && orders.eraseDups.length = 6
-- Peeks and draws share one order until a fresh shuffle.
#guard execute (always cab)
    [.shuffle, .peek, .peek, .position .b, .draw, .position .b, .size, .draw, .draw, .draw, .size] =
  some ([.done, .card (some .c), .card (some .c), .position (some 2), .card (some .c),
    .position (some 1), .count 2, .card (some .a), .card (some .b), .card none, .count 0],
    some [], 0, 1)
#guard execute (pair cab bca) [.shuffle, .draw, .shuffle, .peek] =
  some ([.done, .card (some .c), .done, .card (some .b)], some [.b, .c, .a], 3, 2)
-- A known size consumes no question, even after a draw.
#guard questions (lower ([Request.shuffle, .size].mapM handle) newDeck) = 0
#guard questions (lower ([Request.shuffle, .draw, .size].mapM handle) newDeck) = 1
-- A lost draw changes the deck even though the reply was never seen.
#guard (remaining ((protocol.take 1).map (·, 1000))).length = 6
#guard remaining ((protocol.take 2).map (·, 1000)) = [[.a, .b, .c], [.a, .c, .b]]
#guard remaining ((protocol.take 3).map (·, 1000)) = [[.b, .c], [.c, .b]]
#guard remaining ((protocol.take 4).map (·, 1000)) = [[.b, .c]]
#guard remaining ((protocol.take 5).map (·, 1000)) = []
#guard (List.range 17).all fun budget =>
  ClientSession.checkPrefixes handle view (always abc) otherWorlds opening protocol budget
#guard (List.range 17).all fun budget =>
  ClientSession.checkPrefixes handle view (pair abc abc) (pairWorlds.drop 1) opening longer budget
-- Interruption after expanding the shuffle must keep all six successors.
#guard interrupted.todo.length = 6 && interrupted.done.isEmpty
#guard remaining [(⟨.shuffle, some .done⟩, 1), (⟨.peek, some (.card (some .a))⟩, 1),
  (⟨.draw, none⟩, 1), (⟨.peek, some (.card (some .b))⟩, 1)] = [[.b, .c]]
end Cards
