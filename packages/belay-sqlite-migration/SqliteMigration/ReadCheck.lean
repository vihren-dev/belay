import SqliteMigration.Interaction

set_option doc.verso true

/-! Relate the failure decision before output choices. Both sides see
the same context, query and actual source rows. -/

namespace SqliteMigration.ReadCheck
open Belay.Sqlite.Model Belay.Sqlite.Model.Resolved
open BelaySqlite.Read (check)

variable (ctx : EvalContext) (q : Query) (source : SourceRows)

/-- The two decisions agree at every exit for any run. Proof sketch:
split the common guards in order, then inspect the three overflow outcomes. -/
private theorem exits :
    let actual := check ctx q source (q.run ctx source.rows)
    let old := q.readinessOn ctx source
    (actual = some none ↔ old = .noneFails) ∧ (actual = none ↔ old = .refused) ∧
    (actual = some (some .datatypeMismatch) ↔ old = .fails .datatypeMismatch) ∧
    (actual = some (some .integerOverflow) ↔ old = .fails .integerOverflow) ∧
    (actual = some (some .functionError) ↔ old = .fails .functionError) := by
  simp only [check, Query.readinessOn, Query.readinessWith]
  generalize q.run ctx source.rows = r
  by_cases fault : (source.fault != .none || r.fault == .may) = true
  · simp [fault]
  simp only [ite_eq_right fault]
  cases r.mismatch
  · cases q.overflowOn ctx source.rows with
    | none => simp
    | some flag => cases flag <;> by_cases h : r.fault == .must <;> simp [h]
  · simp

/-- At the shared run, success is exactly the reference no-failure
classification. Proof sketch: compare fault, mismatch, overflow and
forced function failure in evaluation order. -/
theorem success :
    check ctx q source (q.run ctx source.rows) = some none ↔
      q.readinessOn ctx source = .noneFails :=
  (exits ctx q source).1

/-- At the same boundary, refusal has both directions. Proof sketch:
neither type mismatch nor a forced error can be mistaken for refusal. -/
theorem refused :
    check ctx q source (q.run ctx source.rows) = none ↔
      q.readinessOn ctx source = .refused :=
  (exits ctx q source).2.1

/-- Each of the three reached failure classes agrees in both directions,
including precedence when several tests could fail. Proof sketch: split
the shared guards and compare each pair of concrete constructors. -/
theorem exact_errors :
    let actual := check ctx q source (q.run ctx source.rows)
    let old := q.readinessOn ctx source
    (actual = some (some .datatypeMismatch) ↔ old = .fails .datatypeMismatch) ∧
    (actual = some (some .integerOverflow) ↔ old = .fails .integerOverflow) ∧
    (actual = some (some .functionError) ↔ old = .fails .functionError) :=
  (exits ctx q source).2.2

end SqliteMigration.ReadCheck
