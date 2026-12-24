module

public import Belay.Sqlite.Model.Execution.Dispatch.SchemaStepLaws
public import Belay.Sqlite.Model.Mutation.Writes.LiteralDomain
public import Belay.Sqlite.Model.Catalog.DropKeyLaws
import Belay.Sqlite.Model.Catalog.DropShapeLaws
import Belay.Sqlite.Model.Catalog.SchemaLaws
import Belay.Sqlite.Model.Catalog.StoredCellLaws
import Belay.Sqlite.Model.Catalog.TableMutationLaws
import Belay.Sqlite.Model.Mutation.Ddl.UniqueKeyLaws
import all Belay.Sqlite.Model.Execution.Dispatch.SchemaStepLaws
import all Belay.Sqlite.Model.Execution.Dispatch.SchemaTriggers

public section

set_option doc.verso true

/-! Removing an associated TEMP trigger cannot invalidate a surviving table. -/

namespace Belay.Sqlite.Model

/-- Removing a closed set of objects preserves database validity.
Proof sketch: retained tables are unchanged, the remaining indexes
still refer to their owners and the rows move with the tables. -/
theorem Database.Valid.dropClosed {profile : Profile} {db : Database}
    (valid : db.Valid profile) {positions : List Nat} (closed : db.catalog.DropClosed positions) :
    (db.drop positions).Valid profile := by
  refine ⟨?_, Database.EachTable.drop (atom := Table.NotNull) valid.notNull positions,
    Database.EachTable.drop (atom := Table.ChecksHold) valid.check positions,
    Database.EachTable.drop (atom := Table.TypesFit) valid.typesFit positions,
    valid.unique.drop closed.dropCondition⟩
  apply Database.Admitted.ofTables _ (valid.admitted.rowsShaped.drop positions)
  · apply (Database.EveryTable_iff _ _).mpr
    intro position table present
    obtain ⟨old, _, _, found⟩ := Database.table_drop_cases present
    exact valid.admitted.table found
  · rw [Database.drop_catalog]
    exact valid.admitted.catalogSupported.drop closed

/-- Erasing any list of trigger names from a valid database leaves
a valid database.
Proof sketch: each name is missing or names an object that cannot
be a table, so its singleton removal is closed. -/
theorem Database.Valid.eraseTriggers {profile : Profile} {db : Database}
    (valid : db.Valid profile) (names : List Identifier) :
    (names.foldl Database.eraseTrigger db).Valid profile := by
  induction names generalizing db with
  | nil => exact valid
  | cons name names ih =>
    apply ih
    unfold Database.eraseTrigger
    split
    · rename_i position trigger found
      obtain ⟨object, atPosition, kind⟩ := Catalog.findTrigger_some found
      exact valid.dropClosed (Catalog.DropClosed.single valid.admitted.catalogSupported atPosition
        (by simp [kind]))
    · exact valid

/-- Cleanup of dependent triggers touches only TEMP and preserves
the snapshot. Proof sketch: project a replacement at a known slot
and apply the list deletion lemma to the TEMP image. -/
theorem SchemaConnection.eraseTriggers_valid {profile : Profile} {c : SchemaConnection}
    (valid : Holds (Database.Valid profile) c) (bindings : TriggerBindings) (names : List Identifier) :
    Holds (Database.Valid profile) (c.eraseTriggers bindings names) := by
  refine ⟨?_, valid.2⟩
  intro slot image member
  dsimp only [eraseTriggers] at member
  cases replaced : c.state.database.replace .temp (names.foldl Database.eraseTrigger c.state.database.temp) with
  | none => rw [replaced] at member; exact valid.1 _ _ member
  | some updated =>
    rw [replaced, Option.getD_some, Schemas.get_replace replaced] at member
    split at member
    · cases member
      exact (valid.1 .temp _ (Schemas.get_temp _)).eraseTriggers names
    · exact valid.1 _ _ member

/-- Rebinding preserves database validity for every transition.
Proof sketch: every branch changes only the cache, except for removal
of dependent TEMP triggers, which preserves validity separately. -/
theorem SchemaConnection.rebind_valid {profile : Profile} {c : SchemaConnection}
    (valid : Holds (Database.Valid profile) c) (before : Schemas Database) (slot : SchemaId)
    (bindings : TriggerBindings) (statement : Resolved.Statement) (success rolledBack : Bool) :
    Holds (Database.Valid profile) (c.rebind before slot bindings statement success rolledBack) := by
  unfold rebind
  dsimp only
  repeat' split
  all_goals first | exact valid | apply eraseTriggers_valid <;> exact valid

end Belay.Sqlite.Model
