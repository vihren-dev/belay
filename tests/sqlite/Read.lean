import BelaySqlite

/-! Installed standalone consumer for the bind case in p5/reads.
Use only checked syntax and the new interpreter on this import path. -/

namespace ReadClient
open BelaySqlite Belay.Sqlite.Model BelayFoundations.Exec

/-- The two uses of parameter one must agree. -/
def request : Request :=
  ⟨.select [
    .expression (.parameter 1) (some (.ofString "x")) "?1",
    .expression (.arithmetic .add (.parameter 1) (.parameter 2)) (some (.ofString "y")) "?1+?2",
    .expression .null (some (.ofString "missing")) "NULL"] none [] none [] [] none none,
    [.integer 6, .integer 8]⟩

/-- Check the whole reply, successor and receipt on the same initial input. -/
def bindCase : Bool := Id.run do
  let s : Session := { connection := { database := {}, counters := .newConnection } }
  let zero : World Public := fun _ => 0
  let receipt := capture .pinned request s Read.evaluate zero zero
  let some (.value (r, t)) := receipt.check | return false
  return receipt.answers.isEmpty && r.reply == .rows [[.integer 6, .integer 14, .null]] &&
    t.connection == s.connection && t.index == 1

#guard bindCase
#print axioms Read.allowed_deliver
#print axioms Read.allowed_page
#print axioms Read.replay_page
#print axioms Read.installed
#print axioms Read.arranged_sampleTies
#print axioms Read.failure
#print axioms Read.query_exact

end ReadClient
