module

public import Belay.Sqlite.Model.Execution.Claims.RunHoldsLaws
public import Belay.Sqlite.Model.Execution.Dispatch.ScriptRun
public import Belay.Sqlite.Model.Mutation.Exec -- shake: keep
import Belay.Sqlite.Model.Mutation.Ddl.ResolveStatementFactsLaws
import all Belay.Sqlite.Model.Execution.Claims.QueryOutputStepLaws
import all Belay.Sqlite.Model.Execution.Claims.RunHoldsLaws
import all Belay.Sqlite.Model.Execution.Dispatch.CatalogChangeLaws
import all Belay.Sqlite.Model.Execution.Dispatch.ConnectionStep
import all Belay.Sqlite.Model.Execution.Dispatch.ControlRuleLaws
import all Belay.Sqlite.Model.Execution.Dispatch.CreateIndexSuccessLaws
import all Belay.Sqlite.Model.Execution.Dispatch.CreateObjectLaws
import all Belay.Sqlite.Model.Execution.Dispatch.ForeignKeyQueryLaws
import all Belay.Sqlite.Model.Execution.Dispatch.OutputSemantics
import all Belay.Sqlite.Model.Execution.Dispatch.ScriptExecution
import all Belay.Sqlite.Model.Execution.Dispatch.ScriptRun
import all Belay.Sqlite.Model.Execution.Dispatch.StepSemantics
import all Belay.Sqlite.Model.Execution.Dispatch.StepTransitionLaws
import all Belay.Sqlite.Model.Execution.Frame.ReadOnlyShelterLaws
import all Belay.Sqlite.Model.Execution.State.Connection
import all Belay.Sqlite.Model.Execution.State.Output
import all Belay.Sqlite.Model.Execution.State.SqlState

public section

set_option doc.verso true

/-! The schema-only script check uses these step laws for catalog creations and DROP COLUMN. -/

namespace Belay.Sqlite.Model

/-- Whether a resolved statement creates an object with no condition on the stored rows.
CREATE TABLE, VIEW, TRIGGER and a non-unique index qualify. A UNIQUE index needs its own row check. -/
def Resolved.Statement.createsBySchema : Resolved.Statement → Bool
  | .createTable .. | .createView .. | .createTrigger .. => true
  | .createIndex _ _ key => !key.unique
  | .createTableAs .. | .addColumn .. | .dropColumn .. | .drop .. | .rewrite .. | .begin | .commit | .rollback | .insert ..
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

/-! Certify one successful statement from its input resolution state alone. -/

/-- Check whether the schema alone guarantees one successful step for every valid
connection with this resolution state. A BEGIN needs an idle connection. A COMMIT
needs a transaction and disabled foreign-key enforcement. A plain DROP, a setting,
a resolved rewrite, a resolved DROP COLUMN and creations accepted by
{name}`Resolved.Statement.createsBySchema` qualify.
A foreign-key check qualifies when its result row order is determined for every
database. A false value gives no conclusion. -/
def Resolved.Statement.succeedsBySchema (statement : Resolved.Statement) (state : ResolveState) : Bool :=
  match statement with
  | .setting .. | .drop _ none => true
  | .begin => state.saved.isNone
  | .commit => state.saved.isSome && !state.foreignKeys
  | .rewrite .. | .dropColumn .. => true
  | .query .. =>
    (none :: (List.range state.catalog.length).map some).any fun table =>
      statement == keyCheckQuery table && state.catalog.keyCheckOrdered table
  | .createTable .. | .createView .. | .createIndex .. | .createTrigger .. => statement.createsBySchema
  | .createTableAs .. | .addColumn ..
  | .rollback | .drop _ (some _) | .insert .. | .insertSelect .. | .update .. | .delete ..
  | .upsert .. | .prepareError _ => false

/-- For every valid connection and every statement that resolves, a successful
{name}`Resolved.Statement.succeedsBySchema` check guarantees that the step continues
with one execution and a non-error output. No premise concerns the stored row values.
Proof sketch: apply the success rule of the resolved statement. Validity gives the
row-store length for CREATE TABLE. The bound on contributing tables makes the result
of each admitted foreign-key check available even when it contains violations. -/
theorem runScriptStep_succeedsBySchema {context : ResolveContext} {clock : Option Clock} {index : Nat}
    {c : Connection} {statement : Syntax.Statement} {parameters : List Value}
    {resolved : Resolved.Statement} {after : ResolveState}
    (valid : c.state.Holds (Database.Valid Profile.pinned))
    (resolution : resolveStatement context c.resolveState statement = .ok (resolved, after))
    (checked : resolved.succeedsBySchema c.resolveState = true) :
    ∃ output next, runScriptStep context clock index c statement parameters = .continued output next [] ∧
      output.isError = false := by
  unfold Resolved.Statement.succeedsBySchema at checked
  split at checked
  · rw [runScriptStep_setting_eq resolution]
    exact ⟨_, _, rfl, rfl⟩
  · rw [runScriptStep_dropPlain_eq resolution]; exact ⟨_, _, rfl, rfl⟩
  · rw [runScriptStep_begin_eq resolution]
    cases snapshot : c.state.snapshot with
    | none => exact ⟨_, _, rfl, rfl⟩
    | some _ => simp [Connection.resolveState, snapshot] at checked
  · simp only [Bool.and_eq_true] at checked
    obtain ⟨open_, _⟩ := checked
    cases snapshot : c.state.snapshot with
    | none => simp [Connection.resolveState, snapshot] at open_
    | some original => rw [runScriptStep_commit_eq resolution, snapshot]; exact ⟨_, _, rfl, rfl⟩
  · simp only [runScriptStep_rewrite_eq resolution,
      show _ = true from (Resolved.Statement.stepGuards_iff _ _).mp (step_guards_hold resolution rfl valid.1), ite_true]
    exact ⟨_, _, rfl, rfl⟩
  · simp only [runScriptStep_dropColumn_eq resolution,
      show _ = true from (Resolved.Statement.stepGuards_iff _ _).mp (step_guards_hold resolution rfl valid.1), ite_true]
    exact ⟨_, _, rfl, rfl⟩
  · obtain ⟨table, _, accepts⟩ := List.any_eq_true.mp checked
    simp only [Bool.and_eq_true] at accepts
    obtain ⟨kind, ordered⟩ := accepts
    rw [eq_of_beq kind] at resolution
    obtain ⟨actualRows, found⟩ := Database.keyCheckRows_modeled ordered
    have out := runScriptStep_output context clock index c statement parameters
    rw [resolution] at out
    simp only [] at out
    rw [resolvedStepOutput_keyCheck_clock] at out
    obtain ⟨noError, modeled⟩ := resolvedStepOutput_keyCheck_rows index c parameters table actualRows found
    cases step : runScriptStep context clock index c statement parameters with
    | ended reason =>
      rw [step] at out
      exact absurd out.symm (modeled reason)
    | continued output next others =>
      rw [step] at out
      obtain ⟨rfl, rfl⟩ := runScriptStep_readOnly_keeps resolution (.inl ⟨_, _, keyCheckQuery_eq table⟩) step
      exact ⟨output, _, rfl, by rw [show output = _ from out]; exact noError⟩
  all_goals first | exact runScriptStep_create_ok resolution checked valid.1 | contradiction

/-! Steps at equal resolutions have the same behavior on a connection. -/

/-- For every context, clock, statement index, connection, bound values and two statements
that resolve to the same result on the connection, one step of each is the same. Proof
sketch: unfold the step and rewrite both resolutions with the supplied equality. -/
theorem runScriptStep_congr_resolve {context : ResolveContext} {clock : Option Clock} {index : Nat}
    {connection : Connection} {first second : Syntax.Statement} {parameters : List Value}
    (same : resolveStatement context connection.resolveState first =
      resolveStatement context connection.resolveState second) :
    runScriptStep context clock index connection first parameters =
      runScriptStep context clock index connection second parameters := by
  simp only [runScriptStep, runScriptStepWith, same]

end Belay.Sqlite.Model
