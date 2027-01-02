import BelaySqlite.WriteSource

set_option doc.verso true

/-! Fault timing for one selected order. A collected source discards all
partial rows on failure before a consumer can observe them. -/

namespace BelaySqlite.Write
open Belay.Sqlite.Model Belay.Sqlite.Model.Resolved

/-- For any context, query and fixed input, collecting and pulling have
the same support status and failure reason. On success both give the
same rows. On failure collection supplies no rows, even if a pull reader
could have reached earlier rows. Proof sketch: split the guard and
fault decisions in {name}`Query.productionOver`. Only a fault before the
limit on a row-by-row scan can expose a nonempty prefix. -/
theorem collection (ctx : EvalContext) (q : Query) (source : SourceRows) :
    q.productionOver ctx source false =
      (q.productionOver ctx source true).map fun p =>
        if p.failure.isSome then { p with rows := [] } else p := by
  simp only [Query.productionOver, apply_ite (Option.map _)]
  cases q.bindWindow ctx.parameters with
  | none => rfl
  | some bound =>
    simp only [apply_ite (Option.map _)]
    cases (source.rows.map (bound.rowFault ctx)).findIdx? (· == .must) <;>
      simp only [apply_ite (Option.map _)] <;> rfl

/-- On every fixed order whose pull execution reports a prefix and a
failure, a collector reports that same failure with an empty prefix.
Proof sketch: specialize {name}`collection` to the given pull result. -/
theorem collected_failure (ctx : EvalContext) (q : Query) (source : SourceRows)
    (prefixRows : GroupRows) (failure : SourceFailure)
    (pulled : q.productionOver ctx source true = some ⟨prefixRows, some failure⟩) :
    q.productionOver ctx source false = some ⟨[], some failure⟩ := by
  rw [collection, pulled]
  rfl

end BelaySqlite.Write
