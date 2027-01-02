import BelaySqlite

/-! Run the unsorted RETURNING control from p6/writes without the reference,
migration modules or SQL text frontend. -/

namespace WriteClient
open BelaySqlite Belay.Sqlite.Model BelayFoundations.Exec

/-- Give the target a rowid alias and an integer payload. -/
def create : Request :=
  ⟨.createTable (.ofString "t")
    [⟨.ofString "id", some "INTEGER", [.primaryKey false]⟩, ⟨.ofString "x", some "INTEGER", []⟩] [], []⟩

/-- Ask for the payload first so the sorted sample differs from the insert order. -/
def insert : Request :=
  ⟨.insert (.ofString "t") none [[.numeric "1", .numeric "20"], [.numeric "2", .numeric "10"]]
    [] none [.expression (.identifier (.ofString "x") .none) none "x",
      .expression (.identifier (.ofString "id") .none) none "id"], []⟩

/-- Both replies must replay from the same prepared input, reach the
same connection and advance the index once. Reject a missing decision. -/
def sameWrite : Bool := Id.run do
  let s : Session := { connection := { database := {}, counters := .newConnection } }
  let zero : World Public := fun _ => 0
  let .value (result, created) := replay (world zero zero) (step .pinned create s Write.evaluate)
    | return false
  unless result.reply == .done 0 do return false
  let first := capture .pinned insert created Write.evaluate zero zero
  let last := capture .pinned insert created Write.evaluate zero (fun d => Fin.last d.last)
  let some (.value (a, t)) := first.check | return false
  let some (.value (b, u)) := last.check | return false
  let rows : List (List Value) := [[.integer 10, .integer 2], [.integer 20, .integer 1]]
  return a.reply == .rows rows && b.reply == .rows rows.reverse &&
    t.connection == u.connection && t.index == 2 && u.index == 2 &&
    (validate zero (step .pinned insert created Write.evaluate) []).isNone

#guard sameWrite
#print axioms Write.alternatives
#print axioms Write.returned
#print axioms Write.returned_state
#print axioms Write.sample
#print axioms Write.failed
#print axioms Write.collection
#print axioms Write.collected_failure
#print axioms Write.complete_branches
#print axioms Write.incomplete_branches

end WriteClient
