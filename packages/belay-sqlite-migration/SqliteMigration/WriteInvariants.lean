import SqliteMigration.WriteRun
import Belay.Sqlite.Model.Execution.Dispatch.ForeignKeySelectedStatementLaws
import Belay.Sqlite.Model.Execution.Dispatch.ValidAtomsLaws
import Belay.Sqlite.Model.Execution.Frame.AdmittedStatementKeepsLaws

set_option doc.verso true

/-! Transport reference invariants separately. A database can satisfy
one predicate even when another predicate fails. -/

namespace SqliteMigration.WriteInvariants
open Belay.Sqlite.Model BelaySqlite.Write

variable {now : Int} {counts : Counters} {values : List Value}
  {db : Database} {stmt : Resolved.Statement}

/-- For any local statement, every reference preservation law applies
to the new storage effect under the original input and condition.
The predicate holds on success and the image retained by FAIL.
Other errors require nothing. Proof sketch: rewrite the run and use
membership of the first effect in the reference list. -/
theorem preserves {property : Database → Prop} {condition : StatementCondition}
    (law : StatementKeeps property condition) (scope : WriteRun.localStatement stmt = true)
    (initial : property db) (met : condition now counts values stmt db) :
    (localChange now counts values db stmt).run.effect.Satisfies property := by
  rw [WriteRun.local_run now counts values db stmt scope]
  exact law now counts values stmt db initial met _ List.mem_cons_self

/-- Each ready local edit on an admitted database with a valid applied
catalog keeps admission for the same profile on success and on the
image retained by FAIL. No other error image is constrained. Proof
sketch: transport readiness and apply {name}`admitted_statementKeeps`. -/
theorem admission {profile : Profile} (scope : WriteRun.localStatement stmt = true)
    (initial : db.Admitted profile) (valid : stmt.AppliedValid profile.limits db)
    (ready : (localChange now counts values db stmt).run.ready = true) :
    (localChange now counts values db stmt).run.effect.Satisfies (Database.Admitted profile) := by
  rw [WriteRun.local_run now counts values db stmt scope] at ready
  exact preserves (admitted_statementKeeps profile) scope initial ⟨valid, ready⟩

/-- When the four constraint predicates and their statement conditions
hold, a local edit preserves them on success and the image kept by FAIL.
Other errors require nothing. Proof sketch: transport the joint NOT NULL,
type, CHECK and unique-key law without an admission premise. -/
theorem constraints (scope : WriteRun.localStatement stmt = true)
    (initial : db.ConstraintAtoms) (met : stmt.AtomsCondition db) :
    (localChange now counts values db stmt).run.effect.Satisfies Database.ConstraintAtoms :=
  preserves (constraintAtoms_statementKeeps id) scope initial met

/-- Given compatible parent schemas and the statement's schema condition,
each local edit preserves compatibility with the mapping selected by
the resulting catalog on success and FAIL. No other error is constrained.
Proof sketch: transport {name}`parentSchemasCompatibleSelectedKeeps`. -/
theorem parents (scope : WriteRun.localStatement stmt = true)
    (initial : db.ParentSchemasCompatible db.catalog.foreignKeyMapping)
    (met : stmt.ForeignKeySchemaCondition db) :
    (localChange now counts values db stmt).run.effect.Satisfies
      (fun image => image.ParentSchemasCompatible image.catalog.foreignKeyMapping) :=
  preserves parentSchemasCompatibleSelectedKeeps scope initial met

end SqliteMigration.WriteInvariants
