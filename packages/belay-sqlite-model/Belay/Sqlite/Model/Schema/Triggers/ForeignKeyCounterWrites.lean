import Belay.Sqlite.Model.Mutation.ForeignKeys.RowsCounterLaws
import Belay.Sqlite.Model.Schema.Writes.ForeignKeyCounterRun
import Belay.Sqlite.Model.Mutation.Triggers.TriggerRunLaws

set_option doc.verso true

namespace Belay.Sqlite.Model

/-- For an admitted input with unique keys and valid selected row references, enforced
row execution preserves row references in each success or partial FAIL database retained
by the effect. It requires schema comparisons, safe generated programs/actions, a BEFORE
target frame at every fuel and safe raw work. Other error carriers impose nothing here;
SQL restoration of input or snapshot databases is a separate run obligation.
Proof sketch: initialize the counter bound at zero, apply the actual fuel induction, and
use the publication rule that success and FAIL states have counter zero. -/
theorem rowsKeys_rowReferences {profile : Profile} (rules : Resolved.WriteRules) (clock : Int) (target : Nat)
    (work : RowWork) {database : Database} (ready : Database.ForeignKeyReady profile database)
    (references : database.RowReferencesHold database.catalog.foreignKeyMapping)
    (enforced : rules.keys = true)
    (facts : database.catalog.ForeignKeyComparisons)
    (programSafe : ProgramsForeignKeySafe database.catalog rules.programs)
    (actionSafe : ActionsForeignKeySafe database.catalog)
    (before : ∀ fuel, (NestedRun.credited (runRows database.catalog database.catalog.foreignKeyLinks fuel)).BeforeUpdateFrame profile database.catalog rules.programs)
    (safe : work.ForeignKeySafe database.catalog) (plain : Bool) (algorithm : Option ConflictAlgorithm) :
    (rowsKeys rules clock target work database plain algorithm).effect.Satisfies
      (fun result => result.RowReferencesHold result.catalog.foreignKeyMapping) := by
  unfold rowsKeys
  apply keyRun_rowReferences references target plain
  have result := runRows_foreignKeyKeeps profile database.catalog rules.programs facts programSafe actionSafe before
    (rules.depth + 1) (rules.frame clock algorithm) work {rows := database.rows} rfl safe
    ⟨ready, KeyState.CounterBound.start references⟩
  simpa only [Resolved.WriteRules.links, enforced, ite_true] using
    result.imp (fun _ good => good.2) (fun _ good => good.2)

end Belay.Sqlite.Model
