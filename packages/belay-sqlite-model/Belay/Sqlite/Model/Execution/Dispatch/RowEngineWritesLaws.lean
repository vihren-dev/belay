module

public import Belay.Sqlite.Model.Execution.Dispatch.ForeignKeyWrites
public import Belay.Sqlite.Model.Mutation.ForeignKeys.ResultLaws
import Belay.Sqlite.Model.Mutation.ForeignKeys.ResultLaws
import Belay.Sqlite.Model.Mutation.Triggers.TriggerRunLaws
import Belay.Sqlite.Model.Mutation.Writes.RowEngineLaws
import all Belay.Sqlite.Model.Execution.Dispatch.ForeignKeyWrites
import all Belay.Sqlite.Model.Execution.Dispatch.ForeignKeyWritesLaws
import all Belay.Sqlite.Model.Execution.State.KeyRun
import all Belay.Sqlite.Model.Execution.State.Outcome

public section

set_option doc.verso true

/-! The database in each write effect retains the invariant proved for the
row engine by {name}`Belay.Sqlite.Model.runRows_holds` (ADR 0022, D3). -/

namespace Belay.Sqlite.Model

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
  all_goals first | exact every | (subst_vars; exact holds) | skip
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
  keyRun_holds every target plain
    ((runRows_holds laws _ _ _).apply _ work _ (KeyState.holds_start every))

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
      exact drop after (keyRun_ok_catalog deleted) afterEvery
    · exact rowsKeys_holds laws rules clock _ _ every true none
  · exact drop database rfl every

end Belay.Sqlite.Model
