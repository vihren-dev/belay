import Belay.Sqlite.Model.Queries.Steps.SourceBags
import Belay.Sqlite.Model.Bags.Ranked

set_option doc.verso true

/-! Give a derived source its own child relation so each use can choose its own result. -/

namespace Belay.Sqlite.Model.Resolved

open Bags

/-- The possible source states after one join. For a derived source, the caller supplies the
child relation for this occurrence. The index imposes no condition on that relation. Choose
a child ranking for the enclosing cells and join its bag. If the child permits no ranking,
the join permits no state. For any other source, use {name}`QuerySource.joinBag`. A missing
table or unavailable pragma has no possible state. -/
def QuerySource.sourceMeaning (context : EvalContext) (database : Database)
    (initial : Option Database) (state : SourceBag) (join : QuerySource)
    (child : List Value → ND (Ranked (List Value))) : ND SourceBag :=
  match join.source with
  | .subquery _ width =>
    (fun r => state.joinCandidates context join width (Ranked.toBag r)) <$> child state.outer
  | .table _ | .initialTable _ | .each .. | .pragma _ =>
    fun next => join.joinBag context database initial state = some next

/-- For every source other than a derived query, a state is permitted exactly when
{name}`QuerySource.joinBag` returns it. The child relation can be empty.
Proof sketch: inspect the source kind. Each base source uses the bag join directly. -/
theorem QuerySource.sourceMeaning_plain_iff (context : EvalContext) (db : Database)
    (initial : Option Database) (state : SourceBag) (join : QuerySource)
    (plain : join.source.isSubquery = false) (child : List Value → ND (Ranked (List Value)))
    (next : SourceBag) : join.sourceMeaning context db initial state child next ↔
      join.joinBag context db initial state = some next := by
  cases h : join.source <;> simp_all [QuerySource.sourceMeaning, Source.isSubquery]

/-- For any source state, join and list of child rows, joining those rows in the executable
order gives the bag join of their bag. Proof sketch: {name}`ofList_joinRows` preserves the
rows, and both joins update only the rows and width. -/
theorem SourceRows.joinCandidates_toBag (state : SourceRows) (context : EvalContext)
    (join : QuerySource) (width : Nat) (rows : List (List Value)) :
    ({ state with
        rows := joinRows context state.width state.rows join width rows state.outer,
        width := state.width + width } : SourceRows).toBag =
      state.toBag.joinCandidates context join width (Bag.ofList rows) := by
  simp [SourceRows.toBag, SourceBag.joinCandidates, ofList_joinRows]

/-- For any derived source, a permitted child ranking and any list with its bag, the executable
join of that list gives a permitted next state. List order may differ even across child ties.
Proof sketch: supply the child ranking and use {name}`SourceRows.joinCandidates_toBag`. -/
theorem QuerySource.sourceMeaning_of_child (context : EvalContext) (db : Database)
    (initial : Option Database) (state : SourceRows) (join : QuerySource) {index width : Nat}
    (derived : join.source = .subquery index width)
    (child : List Value → ND (Ranked (List Value))) (r : Ranked (List Value))
    (rows : List (List Value)) (allowed : child state.outer r) (same : Bag.ofList rows = r.toBag) :
    join.sourceMeaning context db initial state.toBag child
      ({ state with
        rows := joinRows context state.width state.rows join width rows state.outer,
        width := state.width + width } : SourceRows).toBag := by
  rw [QuerySource.sourceMeaning, derived, SourceRows.joinCandidates_toBag, same]
  exact ⟨r, allowed, rfl⟩

/-- Every state permitted for a derived source is the bag join for some permitted child ranking.
Conversely each such join is permitted. Proof sketch: expose the witness of the child relation. -/
theorem QuerySource.sourceMeaning_derived_iff (context : EvalContext) (db : Database)
    (initial : Option Database) (state : SourceBag) (join : QuerySource) {index width : Nat}
    (derived : join.source = .subquery index width)
    (child : List Value → ND (Ranked (List Value))) (next : SourceBag) :
    join.sourceMeaning context db initial state child next ↔ ∃ r, child state.outer r ∧
      next = state.joinCandidates context join width r.toBag := by
  simp only [QuerySource.sourceMeaning, derived, ND.map_apply]

end Belay.Sqlite.Model.Resolved
