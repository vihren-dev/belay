module

public import Belay.Sqlite.Model.Execution.Dispatch.ForeignKeyEngineLaws
public import Belay.Sqlite.Model.Catalog.DropKeyLaws
public import Belay.Sqlite.Model.Execution.Dispatch.SchemaTriggerLaws
public import Belay.Sqlite.Model.Mutation.Writes.AdmittedEngineLaws
import Belay.Sqlite.Model.Catalog.TableMutationLaws
import Belay.Sqlite.Model.Mutation.Ddl.StatementConditionLaws
import Belay.Sqlite.Model.Mutation.Ddl.SequenceChangeLaws
import Belay.Sqlite.Model.Mutation.Writes.AutomaticKeyLaws
import Belay.Sqlite.Model.Mutation.Writes.UniqueKeyLookupLaws
import Belay.Sqlite.Model.Mutation.Writes.UpsertConstraintLaws
import Belay.Sqlite.Model.Mutation.Writes.RowEngineInvariantLaws
import all Belay.Sqlite.Model.Execution.Dispatch.WriteExecution
import all Belay.Sqlite.Model.Execution.State.SqlState

public section

set_option doc.verso true

/-! The row engine returns a local effect and the companion images of the same execution. -/

namespace Belay.Sqlite.Model

/-- All five parts of validity are preserved by checked row operations.
Proof sketch: combine the existing laws for admission, three row-local
conditions and unique keys, using their pointwise characterizations. -/
theorem validWriteLaws (profile : Profile) : WriteLaws (Database.Valid profile) := by
  have eq : Database.Valid profile = fun db =>
      db.Admitted profile ∧ db.NotNull ∧ db.TypesFit ∧ db.ChecksHold ∧ db.Every Table.keysUniqueFact :=
    funext fun db => propext (Database.valid_iff.trans (and_congr_right fun _ =>
      db.constraintAtoms_iff.trans (and_congr_right fun _ => and_congr_right fun _ =>
        and_congr_right fun _ => db.keysUnique_iff_every)))
  rw [eq]
  exact (admittedWriteLaws profile).and (Table.notNullAtom.facts.laws.and
    (Table.typesFitAtom.facts.laws.and (Table.checksHoldAtom.facts.laws.and keysUniqueFacts.laws)))

/-- No companion images means an unchanged family. Otherwise every
slot carried by the run, including the last flushed focus, is valid. -/
def ValidImages (profile : Profile) (images : Option (Schemas Database)) : Prop :=
  ∀ family, images = some family → ∀ slot db, family.get slot = some db → db.Valid profile

/-- The selected effect and every stored companion satisfy validity together. -/
def KeyRun.Valid (profile : Profile) (run : KeyRun) : Prop :=
  (effectDatabase run.effect).Valid profile ∧ ValidImages profile run.images

/-- Given a valid input and a row result satisfying the state or stop
invariant for its catalog, the resulting key run has a valid effect
database and valid companion images for any target and subquery flag.
Proof sketch: inspect each stop
kind, including immediate foreign-key failure after a partial write. -/
theorem keyRun_valid {profile : Profile} {input : Database} (valid : input.Valid profile)
    (target : Nat) (plain : Bool) {result : Except KeyStop KeyState}
    (holds : ResultHolds (KeyState.Holds (Database.Valid profile) input.catalog)
      (KeyStop.Holds (Database.Valid profile) input.catalog) result) :
    (keyRun input target plain result).Valid profile := by
  refine ⟨keyRun_holds valid target plain holds, ?_⟩
  unfold keyRun
  repeat' split
  all_goals first
    | (intro _ impossible; cases impossible)
    | (subst_vars; exact ((KeyState.holds_iff _ _ _).mp ((ResultHolds.ok_iff _ _ _).mp holds)).2.get)
    | (subst_vars; exact (KeyStop.holds_stopped_iff _ _ _ _ |>.mp ((ResultHolds.error_iff _ _ _).mp holds)).2.get)

/-- The complete nested run preserves the family, including a source
failure following an INSERT SELECT. Proof sketch: initialize all slots
from the caller, lift the engine invariant through sequence handling,
then inspect the optional terminal error. -/
theorem rowsKeys_valid {profile : Profile} {database : Database}
    (valid : database.Valid profile) {images : Option (Schemas Database)} (family : ValidImages profile images)
    (rules : Resolved.WriteRules) (clock : Int) (target : Nat) (work : RowWork) (plain : Bool)
    (algorithm : Option ConflictAlgorithm) (failure : Option ExecutionError) :
    (rowsKeys rules clock target work database plain algorithm failure images).Valid profile := by
  let frame := rules.frame clock algorithm
  have laws := validWriteLaws profile
  have held : ResultHolds (KeyState.Holds (Database.Valid profile) database.catalog)
      (KeyStop.Holds (Database.Valid profile) database.catalog)
      (automaticWork database frame work
        (runRows database.catalog (rules.links database.catalog) (rules.depth + 1) frame work) images) := by
    refine automaticWork_keeps (KeyStop.holds_undescribed _ _) (fun mark =>
      (runRows_holds laws _ _ _).apply _ work _ (KeyState.holds_family valid family mark _)) ?_
    intro state position table rows good found passed admitted _
    exact KeyState.holds_write laws good found passed fun row member =>
      Or.inr (List.all_eq_true.mp admitted row member)
  unfold rowsKeys
  dsimp only
  split
  · exact ⟨valid, fun _ impossible => nomatch impossible⟩
  · exact keyRun_valid valid _ _ held

/-- Given a valid database and valid companion images, dropping a set
of positions closed under catalog dependencies produces a valid key
run for any rules and clock.
Proof sketch:
its success has the original catalog, so the same closure condition
justifies the drop. The sequence edit preserves the row invariant.
A failed DELETE returns its own complete outcome. -/
theorem dropKeys_valid {profile : Profile} {database : Database}
    (valid : database.Valid profile) {images : Option (Schemas Database)} (family : ValidImages profile images)
    (rules : Resolved.WriteRules) (clock : Int) (positions : List Nat)
    (closed : database.catalog.DropClosed positions) :
    (dropKeys rules clock positions database images).Valid profile := by
  have drop (db : Database) (same : db.catalog = database.catalog) (good : db.Valid profile) :
      (db.dropWithSequence positions).Valid profile := by
    rw [Database.dropWithSequence_eq]
    exact Database.editSequence_keeps (validWriteLaws profile) _ (good.dropClosed (same.symm ▸ closed))
  unfold dropKeys
  split
  · rename_i target rest table _
    have kept := rowsKeys_valid valid family rules clock target
      (.delete target (table.scanRows.map (·.rowid)) false true false) true none none
    dsimp only
    split
    · rename_i after deleted
      refine ⟨drop after (keyRun_ok_catalog deleted) ?_, kept.2⟩
      have afterValid := kept.1
      rw [deleted] at afterValid
      exact afterValid
    · exact kept
  · exact ⟨drop database rfl valid, fun _ impossible => nomatch impossible⟩

end Belay.Sqlite.Model
