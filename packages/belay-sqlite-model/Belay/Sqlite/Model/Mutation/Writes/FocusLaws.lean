module

public import Belay.Sqlite.Model.Mutation.Triggers.TriggerRunLaws
public import Belay.Sqlite.Model.Mutation.Writes.RowEngine
import Belay.Sqlite.Model.Catalog.SchemaLaws
import all Belay.Sqlite.Model.Mutation.ForeignKeys.EngineResultLaws
import all Belay.Sqlite.Model.Mutation.ForeignKeys.ForeignKeyState
import all Belay.Sqlite.Model.Mutation.Triggers.TriggerRunLaws
import all Belay.Sqlite.Model.Mutation.Writes.RowEngine

public section

set_option doc.verso true

/-! A nested trigger changes the focus of the row engine without changing
the invariant required of any image. -/

namespace Belay.Sqlite.Model

variable {invariant : Database → Prop} {catalog : Catalog}

/-- If the focused rows and stored images satisfy the invariant, every
image after a successful flush does too. Proof sketch: the replaced slot
has the focused rows. Each other slot keeps its stored image. -/
theorem KeyState.live_holds {state : KeyState} (holds : state.Holds invariant catalog)
    {images : Schemas Database} (live : state.live catalog = some images) :
    ∀ slot image, images.get slot = some image → invariant image := by
  obtain ⟨prior, stored, flushed⟩ := Option.bind_eq_some_iff.mp live
  intro slot image member
  rw [Schemas.get_replace flushed] at member
  split at member
  · cases member
    exact holds.1
  · exact holds.2 prior stored slot image member

/-- A successful return to the caller preserves the invariant if the
nested state has it. Proof sketch: the caller's rows come from the flushed
family and the caller's catalog must agree with the stored catalog. -/
theorem KeyState.resume_holds {caller : SchemaId} {nested : Catalog} {state next : KeyState}
    (holds : state.Holds invariant nested) (ok : state.resume caller catalog nested = some next) :
    next.Holds invariant catalog := by
  unfold resume at ok
  cases live : state.live nested with
  | none => simp [live] at ok
  | some images =>
    cases found : images.get caller with
    | none => simp [live, found] at ok
    | some image =>
      by_cases same : image.catalog = catalog
      · simp [live, found, same, guard] at ok
        subst next catalog
        have all := KeyState.live_holds holds live
        exact ⟨all caller image found, fun _ stored => Option.some.inj stored ▸ all⟩
      · simp [live, found, same, guard] at ok
        cases ok

/-- Returning a nested result preserves the caller's invariant on success,
FAIL and ROLLBACK whenever it holds in the nested result. Errors and
undescribed stops impose no condition. Proof sketch: inspect each branch
and apply {name}`KeyState.resume_holds` to each retained state. -/
theorem KeyResult.resume_holds (caller : SchemaId) (catalog nested : Catalog)
    {result : Except KeyStop KeyState}
    (holds : ResultHolds (KeyState.Holds invariant nested) (KeyStop.Holds invariant nested) result) :
    ResultHolds (KeyState.Holds invariant catalog) (KeyStop.Holds invariant catalog)
      (KeyResult.resume caller catalog nested result) := by
  cases result with
  | ok state =>
    simp only [resume]
    split
    · exact KeyState.resume_holds holds ‹_›
    · trivial
  | error stop =>
    cases stop with
    | stopped _ state =>
      simp only [resume]
      split
      · exact KeyState.resume_holds holds ‹_›
      · trivial
    | error _ _ => simp only [resume]; split <;> trivial
    | undescribed => trivial

/-- If a runner preserves the invariant for all catalogs and links, so
does {name}`runFocused`. Proof sketch: a local call uses the runner directly.
A cross-schema call flushes the current rows, invokes the runner on the
target, then returns to the caller with {name}`KeyResult.resume_holds`. -/
theorem runFocused_keeps (links : List ForeignKeyLink) {run : Catalog → List ForeignKeyLink → NestedRun}
    (keeps : ∀ localCatalog localLinks, NestedRun.Keeps invariant localCatalog (run localCatalog localLinks)) :
    NestedRun.Keeps invariant catalog (runFocused catalog links run) := by
  intro frame work state holds
  unfold runFocused
  split
  · exact keeps _ _ frame work state holds
  · split
    · rename_i images flushed
      have all := KeyState.live_holds holds flushed
      split
      · rename_i image found
        exact KeyResult.resume_holds _ _ _ (keeps _ _ frame work _
          ⟨all frame.slot image found, fun _ stored => Option.some.inj stored ▸ all⟩)
      · trivial
    · trivial

end Belay.Sqlite.Model
