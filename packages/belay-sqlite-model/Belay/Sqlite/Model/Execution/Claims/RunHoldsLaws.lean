module

public import Belay.Sqlite.Model.Execution.Claims.QueryEffectLaws
public import Belay.Sqlite.Model.Execution.Dispatch.ScriptExecution
public import Belay.Sqlite.Model.Execution.Dispatch.SqlExecution
public import Belay.Sqlite.Model.Execution.Dispatch.StepSemantics
public import Belay.Sqlite.Model.Execution.State.Connection
public import Belay.Sqlite.Model.Execution.State.SqlState
import all Belay.Sqlite.Model.Execution.Claims.QueryEffectLaws
import all Belay.Sqlite.Model.Execution.Dispatch.OutputSemantics
import all Belay.Sqlite.Model.Execution.Dispatch.ScriptExecution
import all Belay.Sqlite.Model.Execution.Dispatch.ScriptRun
import all Belay.Sqlite.Model.Execution.Dispatch.SqlExecution
import all Belay.Sqlite.Model.Execution.Dispatch.StepSemantics
import all Belay.Sqlite.Model.Execution.State.Connection
import all Belay.Sqlite.Model.Execution.State.Output
import all Belay.Sqlite.Model.Execution.State.SqlState
import all Belay.Sqlite.Model.Execution.State.StatementExecutionLaws

public section

set_option doc.verso true

/-! One step of a run keeps a property of databases (ADR 0022, D3, slices 2 and 3): the database
of the connection state, and its snapshot when a transaction is open, have the property after the
step, and so does each database of an outcome at which the run halts. This module gives the
invariant of a state and of an outcome, and the theorems of the steps that are the same for every
property, up to {lit}`advanceWith`. The property is a parameter: "keys unique" and the atoms "not
null", "types fit" and "checks hold" are instances, and so is their conjunction. -/

namespace Belay.Sqlite.Model

/-- For the given property of databases and state of a run: the database of the state has the
property, and the snapshot has it when the state has one. A state without a snapshot requires
nothing of the snapshot. -/
def SqlState.Holds (property : Database → Prop) (state : SqlState) : Prop :=
  property state.database ∧ ∀ snapshot, state.snapshot = some snapshot → property snapshot

/-- For the given property of databases and outcome of a run, each database of the outcome has the
property:

* the database of a success;
* the database of a failure;
* the persisted and the visible database of a pending outcome. -/
def Outcome.Holds (property : Database → Prop) : Outcome → Prop
  | .success database | .failure _ _ database => property database
  | .pending persisted visible _ => property persisted ∧ property visible

/-- Decide {name}`Outcome.Holds` by the decision of the property for each database of the
outcome, so that the kernel can check it for a concrete run. -/
instance Outcome.decidableHolds (property : Database → Prop) [DecidablePred property] :
    (outcome : Outcome) → Decidable (outcome.Holds property)
  | .success database | .failure _ _ database => inferInstanceAs (Decidable (property database))
  | .pending persisted visible _ => inferInstanceAs (Decidable (property persisted ∧ property visible))

/-- For the given property of databases and transition: a transition that continues has a state
that satisfies {name}`SqlState.Holds`, and a halt has an outcome that satisfies
{name}`Outcome.Holds`. -/
def SqlTransition.Holds (property : Database → Prop) : SqlTransition → Prop
  | .next state => state.Holds property
  | .halt outcome => outcome.Holds property

variable {property : Database → Prop}

/-- For every property, state and outcome: if the state satisfies {name}`SqlState.Holds` and the
outcome satisfies {name}`Outcome.Holds`, the outcome of {name}`SqlState.finish` satisfies
{name}`Outcome.Holds`. Proof sketch: a pending outcome gets the snapshot as its persisted
database. -/
theorem SqlState.finish_holds {state : SqlState} (holds : state.Holds property) {outcome : Outcome}
    (kept : outcome.Holds property) : (state.finish outcome).Holds property := by
  unfold SqlState.finish
  split
  · exact kept
  · exact ⟨holds.2 _ ‹_›, kept⟩
  · exact ⟨holds.2 _ ‹_›, kept⟩
  · exact kept

/-- For every property, state, position, reason and database: if the state satisfies
{name}`SqlState.Holds` and the database has the property, the outcome of {name}`SqlState.failed`
satisfies {name}`Outcome.Holds`. Proof sketch: a rollback gives the snapshot; every other failure is
{name}`SqlState.finish_holds`. -/
theorem SqlState.failed_holds {state : SqlState} (holds : state.Holds property) (position : Nat)
    (reason : ExecutionError) {database : Database} (kept : property database) :
    (state.failed position reason database).Holds property := by
  unfold SqlState.failed
  split
  · split
    · exact holds.2 _ ‹_›
    · exact SqlState.finish_holds holds kept
  · exact SqlState.finish_holds holds kept

/-- For every property, state, position and effect: if the state satisfies
{name}`SqlState.Holds` and the effect satisfies the property ({name}`Effect.Satisfies`), the
transition of {name}`SqlState.publish` satisfies {name}`SqlTransition.Holds`. Proof sketch: a
success continues with the database of the effect; an error halts with the reached database of a
FAIL failure or with the database of the state ({name}`SqlState.failed_holds`). -/
theorem SqlState.publish_holds {state : SqlState} (holds : state.Holds property) (position : Nat)
    {effect : Effect} (kept : effect.Satisfies property) : (state.publish position effect).Holds property := by
  cases effect with
  | ok database => exact ⟨kept database (.inl rfl), holds.2⟩
  | error failure =>
    obtain ⟨reason, reached⟩ := failure
    refine SqlState.failed_holds holds position reason ?_
    split
    · subst reason
      exact kept reached (.inr rfl)
    · exact holds.1

/-- For every property, position, statement, state and effect: if the state satisfies
{name}`SqlState.Holds` and the effect satisfies the property ({name}`Effect.Satisfies`), the
transition of {name}`advanceWith` satisfies {name}`SqlTransition.Holds`. Proof sketch: BEGIN copies
the database into the snapshot, COMMIT drops the snapshot, ROLLBACK restores it, a failure of
them is {name}`SqlState.finish_holds`, and every other statement is
{name}`SqlState.publish_holds`. -/
theorem advanceWith_holds (position : Nat) (statement : Resolved.Statement) {state : SqlState}
    (holds : state.Holds property) {effect : Effect} (kept : effect.Satisfies property) :
    (advanceWith position statement state effect).Holds property := by
  cases statement with
  | begin =>
    dsimp only [advanceWith]
    split
    · exact SqlState.finish_holds holds holds.1
    · exact ⟨holds.1, fun _ same => Option.some.inj same ▸ holds.1⟩
  | commit =>
    dsimp only [advanceWith]
    split
    · exact holds.1
    · exact ⟨holds.1, fun _ same => nomatch same⟩
  | rollback =>
    dsimp only [advanceWith]
    split
    · exact holds.1
    · exact ⟨holds.2 _ ‹_›, fun _ same => nomatch same⟩
  | createTableAs | createTable | createView | createIndex | createTrigger | addColumn | rewrite | dropColumn | drop | insert | upsert | insertSelect | update | delete
  | prepareError | query | setting => exact SqlState.publish_holds holds position kept

/-- For every property, counts and transition that satisfies {name}`SqlTransition.Holds`, the
transition with the counts applied ({name}`SqlTransition.counted`) satisfies it too. Proof sketch:
the counters are no part of the database or the snapshot. -/
theorem SqlTransition.counted_holds (counts : Counts) {transition : SqlTransition}
    (holds : transition.Holds property) : (transition.counted counts).Holds property := by
  cases transition <;> exact holds

/-! Preservation through resolved execution. One condition reads the actual evaluator inputs;
readiness, when needed, is part of that condition. One induction preserves every outcome database. -/

/-- A proposition about the clock, visible counters, parameters, statement and database passed to
{name}`runStatement`. A readiness condition can inspect all five inputs. Use
{lean}`fun (_ : Int) (_ : Counters) (_ : List Value) (_ : Resolved.Statement) (_ : Database) => True`
when a property needs no condition. -/
abbrev StatementCondition := Int → Counters → List Value → Resolved.Statement → Database → Prop

/-- For the given read function and every clock, counters, parameters, statement and database, if the database has the property
and the condition holds on those inputs, every effect in {name}`StatementRun.effects` of
{name}`runStatement` satisfies the property. The read function supplies the image for queries
and subqueries. It defaults to the target database. Success and partial constraint FAIL constrain the
returned database; every other error requires nothing of its effect database. -/
def StatementKeeps (property : Database → Prop) (condition : StatementCondition)
    (read : Database → Database := id) : Prop :=
  ∀ clock counters parameters statement database,
    property database → condition clock counters parameters statement database →
      ∀ effect ∈ (runStatement clock counters parameters statement database none (read database)).effects, effect.Satisfies property

/-- For the given condition, position, script and state, each reached statement meets the condition
with the actual clock, visible counters, parameters and database used by {name}`advance`.
The empty script and the suffix after a halt require nothing. -/
def RunConditionsWith (condition : StatementCondition) (position : Nat) :
    List (Resolved.Statement × List Value) → SqlState → Prop
  | [], _ => True
  | (statement, parameters) :: rest, state =>
    condition (state.clock position) (state.counters.view statement.counterReads) parameters statement state.database ∧
      match advance position statement parameters state with
      | .halt _ => True
      | .next next => RunConditionsWith condition (position + 1) rest next

/-- For every condition and statement test: if an accepted statement meets the condition for every
clock, counters, parameters and database, a script of accepted statements meets
{name}`RunConditionsWith` from every position and state. Proof sketch: follow each reached transition. -/
theorem RunConditionsWith.of_unconditioned {condition : StatementCondition}
    {unconditioned : Resolved.Statement → Bool}
    (free : ∀ clock counters parameters statement database,
      unconditioned statement = true → condition clock counters parameters statement database) :
    ∀ (position : Nat) (script : List (Resolved.Statement × List Value)) (state : SqlState),
      (script.all fun item => unconditioned item.1) = true → RunConditionsWith condition position script state
  | _, [], _, _ => trivial
  | position, (statement, parameters) :: rest, state, all => by
    simp only [List.all_cons, Bool.and_eq_true] at all
    refine ⟨free _ _ _ _ _ all.1, ?_⟩
    cases advance position statement parameters state with
    | halt _ => trivial
    | next next => exact RunConditionsWith.of_unconditioned free (position + 1) rest next all.2

variable {condition : StatementCondition}

/-- For every property, condition and resolved step: preservation evidence, the property on the
state and its snapshot, and the condition at the actual evaluator inputs imply the property on
every database carried by the transition. Proof sketch: apply {name}`advanceWith_holds` to the
canonical member of the effects, then transport the result through counter updates. -/
theorem advance_holds (keeps : StatementKeeps property condition) (position : Nat) (statement : Resolved.Statement)
    (parameters : List Value) {state : SqlState} (holds : state.Holds property)
    (met : condition (state.clock position) (state.counters.view statement.counterReads)
      parameters statement state.database) : (advance position statement parameters state).Holds property :=
  SqlTransition.counted_holds _ (advanceWith_holds position statement holds
    (keeps _ _ parameters statement _ holds.1 met _ (StatementRun.effect_mem_effects _)))

/-- For every property, condition, position, script and state: preservation evidence, the property
on the state and its snapshot, and conditions at every reached step imply the property on the
success/failure database and both persisted and visible databases of a pending outcome.
Proof sketch: one script induction applies {name}`advance_holds`; EOF uses {name}`SqlState.finish_holds`. -/
theorem runSqlFrom_holds (keeps : StatementKeeps property condition) :
    ∀ (position : Nat) (script : List (Resolved.Statement × List Value)) {state : SqlState},
      state.Holds property → RunConditionsWith condition position script state →
        (runSqlFrom position script state).Holds property
  | _, [], _, holds, _ => SqlState.finish_holds holds holds.1
  | position, (statement, parameters) :: rest, state, holds, conditions => by
    have step := advance_holds keeps position statement parameters holds conditions.1
    have later := conditions.2
    unfold runSqlFrom
    revert step later
    cases advance position statement parameters state with
    | halt outcome => exact fun step _ => step
    | next next => exact fun step later => runSqlFrom_holds keeps (position + 1) rest step later

/-- For every property, condition, script and database: preservation evidence, the property on the
database and the script's reached conditions imply the property on every outcome database.
Proof sketch: apply {name}`runSqlFrom_holds` at position zero without a transaction snapshot. -/
theorem runSql_holds (keeps : StatementKeeps property condition) (script : List (Resolved.Statement × List Value))
    {database : Database} (holds : property database) (conditions : RunConditionsWith condition 0 script { database }) :
    (runSql script database).Holds property :=
  runSqlFrom_holds keeps 0 script ⟨holds, fun _ same => nomatch same⟩ conditions

/-- For every two properties and conditions, preservation evidence for each gives evidence for their
conjunction, with both conditions on the same evaluator inputs. Proof sketch: every kept effect
database satisfies each property independently. -/
theorem StatementKeeps.and {other : Database → Prop} {otherCondition : StatementCondition}
    (first : StatementKeeps property condition) (second : StatementKeeps other otherCondition) :
    StatementKeeps (fun database => property database ∧ other database)
      (fun clock counters parameters statement database =>
        condition clock counters parameters statement database ∧ otherCondition clock counters parameters statement database) :=
  fun clock counters parameters statement database holds met effect member after kept =>
    ⟨first clock counters parameters statement database holds.1 met.1 effect member after kept,
      second clock counters parameters statement database holds.2 met.2 effect member after kept⟩

/-- For every two properties, an implication between them transports the property on a state and
its snapshot. Proof sketch: apply the implication separately to both databases. -/
theorem SqlState.Holds.mono {other : Database → Prop} {state : SqlState} (holds : state.Holds property)
    (implies : ∀ database, property database → other database) : state.Holds other :=
  ⟨implies _ holds.1, fun snapshot same => implies _ (holds.2 snapshot same)⟩

/-- Every script meets the true condition from every position and state.
Proof sketch: every statement passes the constant test in {name}`RunConditionsWith.of_unconditioned`. -/
theorem RunConditionsWith.always (position : Nat) (script : List (Resolved.Statement × List Value))
    (state : SqlState) : RunConditionsWith (fun _ _ _ _ _ => True) position script state :=
  RunConditionsWith.of_unconditioned (unconditioned := fun _ => true) (fun _ _ _ _ _ _ => trivial)
    position script state (by simp)

/-- For every condition, position, script and state: reached conditions and the supported-run check
imply those conditions together with raw statement readiness at the same actual inputs. The state
check also requires counter knowledge; only its raw-readiness implication is used here.
Proof sketch: follow the reached transitions and project each state's support check. -/
theorem RunConditionsWith.with_ready :
    ∀ (position : Nat) (script : List (Resolved.Statement × List Value)) (state : SqlState),
      RunConditionsWith condition position script state → supportedSqlFrom position script state = true →
      RunConditionsWith (fun clock counters parameters statement database =>
        condition clock counters parameters statement database ∧
          (runStatement clock counters parameters statement database).ready = true) position script state
  | _, [], _, _, _ => trivial
  | position, (statement, parameters) :: rest, state, met, supported => by
    simp only [supportedSqlFrom, Bool.and_eq_true] at supported
    refine ⟨⟨met.1, (Bool.and_eq_true_iff.mp supported.1).1⟩, ?_⟩
    have later := met.2
    have readyLater := supported.2
    unfold advance at later ⊢
    revert later readyLater
    cases advanceRun position statement state
      (SqlState.statementRun state (state.clock position) parameters statement) with
    | halt _ => exact fun _ _ => trivial
    | next next => exact RunConditionsWith.with_ready (position + 1) rest next

/-! Conditions follow every reached execution, with its selected clock, visible counters and
parameters. An invariant guard admits obligations derived from the current state. -/

/-- For the given surface step, each successful resolution with a selected clock and a supported
state run meets the condition on its actual evaluator inputs. A failed resolution, missing clock
or failed support gate requires nothing. Use a condition that ignores unused inputs. -/
def ScriptStepCondition (condition : StatementCondition) (context : ResolveContext) (clock : Option Clock)
    (index : Nat) (connection : Connection) (statement : Syntax.Statement) (parameters : List Value) : Prop :=
  ∀ resolved after value,
    resolveStatement context connection.resolveState statement = .ok (resolved, after) →
    statementClock clock index resolved = some value →
    (connection.state.statementRun value parameters resolved).ready = true →
    condition value (connection.state.counters.view resolved.counterReads) parameters resolved connection.state.database

/-- For the given invariant and execution condition, each reached step meets its condition when
its current database and snapshot have the invariant. The rest is required for every continuing
execution's next connection. Empty scripts and suffixes after ended steps require nothing.
A state without the invariant requires no head condition; its continuing suffix is still checked. -/
def ScriptConditionsWith (property : Database → Prop) (condition : StatementCondition)
    (context : ResolveContext) (clock : Option Clock) (index : Nat) (connection : Connection) :
    List (Syntax.Statement × List Value) → Prop
  | [] => True
  | (statement, parameters) :: rest =>
    (connection.state.Holds property → ScriptStepCondition condition context clock index connection statement parameters) ∧
      match runScriptStep context clock index connection statement parameters with
      | .ended _ => True
      | stepped@(.continued ..) =>
        ∀ execution ∈ stepped.executions,
          ScriptConditionsWith property condition context clock (index + 1) execution.next rest

/-- If every step on every state with the invariant meets its execution condition, every script
meets the guarded reached conditions from every index and connection. This constructs obligations;
it assumes no preservation theorem. Proof sketch: supply the head implication and follow all next connections. -/
theorem ScriptConditionsWith.of_invariant {property : Database → Prop} {condition : StatementCondition}
    (context : ResolveContext) (clock : Option Clock)
    (derive : ∀ index connection statement parameters, connection.state.Holds property →
      ScriptStepCondition condition context clock index connection statement parameters) :
    ∀ index connection script, ScriptConditionsWith property condition context clock index connection script
  | _, _, [] => trivial
  | index, connection, (statement, parameters) :: rest => by
    refine ⟨derive index connection statement parameters, ?_⟩
    cases runScriptStep context clock index connection statement parameters with
    | ended _ => trivial
    | continued output next others =>
      exact fun execution _ => ScriptConditionsWith.of_invariant context clock derive (index + 1) execution.next rest

end Belay.Sqlite.Model
