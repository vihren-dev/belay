module

public import Belay.Sqlite.Model.Execution.Dispatch.ScriptRun
public import Belay.Sqlite.Model.Mutation.Writes.DatabaseConstraints
import Belay.Sqlite.Model.Mutation.Ddl.ResolvedStepGuardsLaws
import all Belay.Sqlite.Model.Execution.Dispatch.ConnectionStep
import all Belay.Sqlite.Model.Execution.Dispatch.CreateObjectRulesLaws
import all Belay.Sqlite.Model.Execution.Dispatch.CreateTableRuleLaws
import all Belay.Sqlite.Model.Execution.Dispatch.OrdinaryStepOkLaws
import all Belay.Sqlite.Model.Execution.Dispatch.ScriptRun
import all Belay.Sqlite.Model.Execution.Dispatch.StatementExecution
import all Belay.Sqlite.Model.Execution.State.Clock
import all Belay.Sqlite.Model.Execution.State.Connection
import all Belay.Sqlite.Model.Execution.State.Output
import all Belay.Sqlite.Model.Execution.State.SqlState
import all Belay.Sqlite.Model.Execution.State.StatementOutput

public section

set_option doc.verso true

/-! The schema-only script check uses these step laws for catalog creations and DROP COLUMN. -/

namespace Belay.Sqlite.Model

/-- Whether a resolved statement creates an object with no condition on the stored rows.
CREATE TABLE, VIEW, TRIGGER and a non-unique index qualify. A UNIQUE index needs its own row check. -/
def Resolved.Statement.createsBySchema : Resolved.Statement → Bool
  | .createTable .. | .createView .. | .createTrigger .. => true
  | .createIndex _ _ key => !key.unique
  | .addColumn .. | .dropColumn .. | .drop .. | .rewrite .. | .begin | .commit | .rollback | .insert ..
  | .update .. | .upsert .. | .insertSelect .. | .delete .. | .prepareError _ | .query .. | .setting .. => false

/-- Each resolved creation that passes {name}`Resolved.Statement.createsBySchema` succeeds on every
valid input database. The script step continues with a non-error output and has no alternative execution.
Proof sketch: the resolver and validity supply the append position, row alignment and index table.
For each kind of creation the ordinary step then stores the extended database. -/
theorem runScriptStep_create_ok {context : ResolveContext} {clock : Option Clock} {index : Nat}
    {c : Connection} {statement : Syntax.Statement} {parameters : List Value} {resolved : Resolved.Statement}
    {after : ResolveState} {profile : Profile}
    (found : resolveStatement context c.resolveState statement = .ok (resolved, after))
    (creates : resolved.createsBySchema = true) (valid : c.state.database.Valid profile) :
    ∃ output next, runScriptStep context clock index c statement parameters = .continued output next [] ∧
      output.isError = false := by
  have guards := step_guards_hold found rfl valid
  rw [Resolved.Statement.stepGuards_iff] at guards
  cases resolved <;> simp only [Resolved.Statement.createsBySchema, Bool.not_eq_true'] at creates
  all_goals try contradiction
  case createTable =>
    obtain ⟨atEnd, aligned⟩ := guards
    simp [-and_true, runScriptStep_createTable_eq found, atEnd, aligned, Output.isError]
    exact ⟨_, ⟨rfl, trivial⟩, rfl⟩
  case createIndex =>
    obtain ⟨pos, aligned, present⟩ := guards
    obtain ⟨table, tableAt⟩ := Option.isSome_iff_exists.mp present
    simp [-and_true, runScriptStep_createIndex_eq found, pos, aligned, tableAt, creates, Output.isError]
    exact ⟨_, ⟨rfl, trivial⟩, rfl⟩
  case createView =>
    obtain ⟨pos, aligned⟩ := guards
    simp [-and_true, runScriptStep_createView_eq found, pos, aligned, Output.isError]
    exact ⟨_, ⟨rfl, trivial⟩, rfl⟩
  case createTrigger =>
    obtain ⟨pos, aligned⟩ := guards
    simp [-and_true, runScriptStep_createTrigger_eq found, pos, aligned, Output.isError]
    exact ⟨_, ⟨rfl, trivial⟩, rfl⟩

end Belay.Sqlite.Model
