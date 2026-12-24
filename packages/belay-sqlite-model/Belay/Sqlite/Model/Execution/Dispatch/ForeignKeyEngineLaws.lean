module

public import Belay.Sqlite.Model.Execution.Dispatch.WriteExecution
public import Belay.Sqlite.Model.Mutation.ForeignKeys.EngineResultLaws
import Belay.Sqlite.Model.Catalog.DropShapeLaws
import Belay.Sqlite.Model.Mutation.Triggers.TriggerRunLaws
import Belay.Sqlite.Model.Mutation.Writes.RowEngineInvariantLaws
import all Belay.Sqlite.Model.Execution.Dispatch.WriteExecution
import all Belay.Sqlite.Model.Execution.State.SqlState

import Belay.Sqlite.Model.Mutation.Writes.AutomaticKeyLaws
import all Belay.Sqlite.Model.Mutation.ForeignKeys.ForeignKeyState
import all Belay.Sqlite.Model.Mutation.ForeignKeys.EngineResultLaws

import Belay.Sqlite.Model.Mutation.Ddl.SequenceChangeLaws

public section

set_option doc.verso true

/-! Properties of statement runs that use the row engine for foreign-key checking. -/

namespace Belay.Sqlite.Model

/-- For every input database, table, flag, result and database: if the run ({name}`keyRun`)
succeeds with the database, the database has the input's catalog. Proof sketch: the success is
the state's rows over the input catalog ({name}`KeyState.database`). -/
theorem keyRun_ok_catalog {input result : Database} {target : Nat} {plain : Bool}
    {outcome : Except KeyStop KeyState}
    (ok : (keyRun input target plain outcome).effect = .ok result) : result.catalog = input.catalog := by
  unfold keyRun at ok
  repeat' split at ok
  all_goals cases ok <;> exact KeyState.database_catalog _ _

/-- For every database, positions, rules and result: if DROP TABLE with foreign keys
({name}`dropKeys`) succeeds, the result's catalog is the input catalog without the objects at the
positions, as for the plain DROP. Proof sketch: the DELETE keeps the catalog
({name}`keyRun_ok_catalog`) and {name}`Database.drop` removes the objects. -/
theorem dropKeys_ok_catalog {database result : Database} {rules : Resolved.WriteRules} {clock : Int}
    {positions : List Nat} (ok : (dropKeys rules clock positions database).effect = .ok result) :
    result.catalog = database.catalog.drop positions := by
  unfold dropKeys at ok
  split at ok
  · simp only [] at ok
    split at ok
    · rename_i after deleted
      cases ok
      simp only [Database.dropWithSequence_eq, Database.editSequence_catalog, Database.drop_catalog, keyRun_ok_catalog deleted]
    · rename_i failed
      rw [failed] at ok
      cases ok
  · cases ok; rw [Database.dropWithSequence_eq, Database.editSequence_catalog, Database.drop_catalog]

/-! The database in each write effect retains the invariant proved for the
row engine by {name}`Belay.Sqlite.Model.runRows_holds` (ADR 0022, D3). -/

variable {invariant : Database → Prop}

/-- For every invariant, input database, target, flag and result of the row engine: if the input
database has the property and the result keeps the invariant over the input catalog (a
success satisfies {name}`KeyState.Holds` and a stop {name}`KeyStop.Holds`), the
database of the effect of {name}`keyRun` ({name}`effectDatabase`) has the property. Proof sketch: that
database is the input database or the database of the reached state. -/
theorem keyRun_holds {input : Database} (every : invariant input) (target : Nat) (plain : Bool)
    {result : Except KeyStop KeyState}
    (holds : ResultHolds (KeyState.Holds invariant input.catalog) (KeyStop.Holds invariant input.catalog) result) :
    invariant (effectDatabase (keyRun input target plain result).effect) := by
  unfold keyRun
  repeat' split
  all_goals first | exact every | (subst_vars; exact holds.1) | skip
  all_goals simp_all [effectDatabase, ResultHolds.ok_iff, ResultHolds.error_iff,
    KeyStop.holds_stopped_iff, KeyState.holds_iff]

/-- For every invariant with {name}`WriteLaws`, rules, clock value, target, work, database, flag and
algorithm: if the database has the property, the database of the effect
of {name}`rowsKeys` has it. Proof sketch: {name}`keyRun_holds` of {name}`runRows_holds` from the
state with the rows of the database ({name}`KeyState.holds_start`). -/
theorem rowsKeys_holds (laws : WriteLaws invariant) (rules : Resolved.WriteRules) (clock : Int) (target : Nat)
    (work : RowWork) {database : Database} (every : invariant database) (plain : Bool)
    (algorithm : Option ConflictAlgorithm) :
    invariant (effectDatabase (rowsKeys rules clock target work database plain algorithm).effect) :=
  by
    unfold rowsKeys
    apply keyRun_holds every target plain
    refine automaticWork_keeps (by trivial) (fun mark =>
      (runRows_holds laws _ _ _).apply _ work _ (KeyState.holds_of_rows rfl rfl (KeyState.holds_start every))) ?_
    intro state position table rows held found passed admitted _
    exact KeyState.holds_write laws held found passed fun row member =>
      Or.inr (List.all_eq_true.mp admitted row member)

/-- For every invariant with {name}`WriteLaws`, rules, clock value, positions and database: if the
database has the property, and DROP at the positions keeps the property of a database with the
catalog of the database ({lit}`drop`), the database of the effect of
{name}`dropKeys` has it. Proof sketch: the DELETE of the rows is {name}`rowsKeys_holds`; after it
the catalog is the input catalog ({name}`keyRun_ok_catalog`), so the drop keeps the property. -/
theorem dropKeys_holds (laws : WriteLaws invariant) (rules : Resolved.WriteRules) (clock : Int) (positions : List Nat)
    {database : Database} (every : invariant database)
    (drop : ∀ other : Database, other.catalog = database.catalog → invariant other →
      invariant (other.drop positions)) :
    invariant (effectDatabase (dropKeys rules clock positions database).effect) := by
  unfold dropKeys
  split
  · dsimp only
    split
    · rename_i target _ table _ _ after deleted
      have afterEvery := rowsKeys_holds laws rules clock target
        (.delete target (table.scanRows.map (·.rowid)) false true false) every true none
      rw [deleted] at afterEvery
      simp only [Database.dropWithSequence_eq, effectDatabase]
      exact Database.editSequence_keeps laws _ (drop after (keyRun_ok_catalog deleted) afterEvery)
    · exact rowsKeys_holds laws rules clock _ _ every true none
  · simp only [Database.dropWithSequence_eq, effectDatabase]
    exact Database.editSequence_keeps laws _ (drop database rfl every)

end Belay.Sqlite.Model
