module

public import Belay.Sqlite.Model.Execution.Claims.RunHoldsLaws
public import Belay.Sqlite.Model.Execution.Dispatch.SchemaStep
import Belay.Sqlite.Model.Catalog.SchemaLaws
import all Belay.Sqlite.Model.Execution.Claims.RunHoldsLaws
import all Belay.Sqlite.Model.Execution.Dispatch.SchemaStep

public section

set_option doc.verso true

/-! Local effects and transaction boundaries on a family of images. -/

namespace Belay.Sqlite.Model.SchemaConnection

/-- Focusing MAIN on any connection yields its visible image, saved
image and connection-wide counters and settings. Proof sketch: unfold
the two MAIN projections and split on the optional saved images. -/
theorem focus_main (c : SchemaConnection) :
    c.focus .main = some
      { state := { database := c.state.database.main, snapshot := c.state.snapshot.map (·.main),
                   clock := c.state.clock, counters := c.state.counters },
        foreignKeys := c.foreignKeys, recursiveTriggers := c.recursiveTriggers } := by
  cases h : c.state.snapshot <;> simp [focus, h]

/-- Every local publication takes its counters from the matching local
execution, even when a rollback restored both images. Proof sketch:
split on replacement and read the counters of the resulting state. -/
theorem publish_counters {c result : SchemaConnection} {p : SchemaPlan} {localResult : Connection}
    (ok : c.publish p localResult = some result) :
    result.state.counters = localResult.state.counters := by
  unfold publish at ok
  cases h : c.state.database.replace p.slot localResult.state.database <;> simp [h] at ok
  subst result
  rfl

/-- When the local result has a snapshot after the statement,
successful publication cannot change another slot. Proof sketch: the next snapshot
is present, so the visible family is exactly the local replacement.
Apply {name}`Schemas.get_replace_other` to that replacement. -/
theorem publish_other {c result : SchemaConnection} {p : SchemaPlan} {localResult : Connection}
    (ok : c.publish p localResult = some result)
    (openAfter : localResult.state.snapshot.isSome = true) (slot : SchemaId) (other : slot ≠ p.slot) :
    result.state.database.get slot = c.state.database.get slot := by
  unfold publish at ok
  cases h : c.state.database.replace p.slot localResult.state.database <;> simp [h, openAfter] at ok
  subst result
  exact Schemas.get_replace_other h other

/-- Given a saved family and an explicit rollback whose local result
has no snapshot, successful publication restores that family and clears
the snapshot. Proof sketch: the local rollback
closes the transaction, so publication selects the saved family. -/
theorem publish_rollback {c result : SchemaConnection} {p : SchemaPlan} {localResult : Connection}
    {saved : Schemas Database} (before : c.state.snapshot = some saved)
    (rollback : p.statement = .rollback) (closed : localResult.state.snapshot = none)
    (ok : c.publish p localResult = some result) :
    result.state.database = saved ∧ result.state.snapshot = none := by
  unfold publish at ok
  cases h : c.state.database.replace p.slot localResult.state.database <;>
    simp [h, before, rollback, closed, Resolved.Statement.commits] at ok
  subst result
  exact ⟨rfl, rfl⟩

/-- A property of each visible database and every database saved for
rollback. A missing attachment supplies no database to check. -/
def Holds (property : Database → Prop) (c : SchemaConnection) : Prop :=
  (∀ slot image, c.state.database.get slot = some image → property image) ∧
  ∀ saved, c.state.snapshot = some saved →
    ∀ slot image, saved.get slot = some image → property image

/-- A local step starts with the property for its target and rollback
image. Proof sketch: project the visible image and split on the saved
family. In the open case the saved image must also exist. -/
theorem focus_holds {property : Database → Prop} {c : SchemaConnection} {slot : SchemaId}
    {target : Connection} (holds : Holds property c) (found : c.focus slot = some target) :
    target.state.Holds property := by
  unfold focus at found
  cases current : c.state.database.get slot with
  | none => simp [current] at found
  | some image =>
    cases saved : c.state.snapshot with
    | none =>
      simp [current, saved] at found
      subst target
      exact ⟨holds.1 _ _ current, by simp⟩
    | some before =>
      cases prior : before.get slot with
      | none => simp [current, saved, prior] at found
      | some old =>
        simp [current, saved, prior] at found
        subst target
        refine ⟨holds.1 _ _ current, ?_⟩
        intro copy same
        cases same
        exact holds.2 _ saved _ _ prior

/-- Installing a local result preserves a property of all images if
the target still has it. Proof sketch: replacement changes exactly one
slot. Rollback chooses an already valid saved family. A new snapshot
uses either the old snapshot or the old visible family. -/
theorem publish_holds {property : Database → Prop} {c result : SchemaConnection}
    {p : SchemaPlan} {localResult : Connection} (holds : Holds property c)
    (after : property localResult.state.database) (ok : c.publish p localResult = some result) :
    Holds property result := by
  have previous : ∀ slot image, (c.state.snapshot.getD c.state.database).get slot = some image →
      property image := by
    cases saved : c.state.snapshot with
    | none => exact holds.1
    | some old => exact holds.2 _ saved
  unfold publish at ok
  cases replaced : c.state.database.replace p.slot localResult.state.database with
  | none => simp [replaced] at ok
  | some updated =>
    have current : ∀ slot image, updated.get slot = some image → property image := by
      intro slot image member
      rw [Schemas.get_replace replaced] at member
      split at member
      · cases member
        exact after
      · exact holds.1 _ _ member
    simp [replaced] at ok
    subst result
    constructor
    · have choose (test : Prop) [Decidable test] :
          ∀ slot image, (if test then c.state.snapshot.getD updated else updated).get slot = some image →
            property image := by
        split
        · cases saved : c.state.snapshot with
          | none => exact current
          | some old => exact holds.2 _ saved
        · exact current
      exact choose _
    · intro saved found
      dsimp only at found
      split at found
      · cases found
        exact previous
      · contradiction

end Belay.Sqlite.Model.SchemaConnection
