import Belay.Sqlite.Claims.Equivalence

set_option doc.verso true

namespace Belay.Sqlite

/-- The optional return value and complete output trace of a run, omitting its connection.
For example, equal observations can hide different pragma settings or counters. Use the
complete {name}`Sql.EquivAt` relation when continuations may inspect connection state. -/
def SqlRun.observation {α : Type} (result : SqlRun α) : Option α × List Reply :=
  (result.value, result.replies)

/-- Compare the possible return values and concrete reply traces. A missing
return marks a stop. Later SQL can inspect state omitted by this projection. -/
def Sql.ObservationEquivAt {α : Type} (first second : Sql α)
    (state : ExecutionContext) : Prop :=
  observationProfile (first.Branch state.clock state.index state.connection) SqlRun.observation =
  observationProfile (second.Branch state.clock state.index state.connection) SqlRun.observation

/-- Full equivalence preserves the reply projection.
Proof sketch: replace the complete branch predicate before projecting. -/
theorem Sql.EquivAt.observation {α : Type} {first second : Sql α} {state : ExecutionContext}
    (same : first.EquivAt second state) : first.ObservationEquivAt second state := by
  unfold ObservationEquivAt
  rw [same.branches]

end Belay.Sqlite
