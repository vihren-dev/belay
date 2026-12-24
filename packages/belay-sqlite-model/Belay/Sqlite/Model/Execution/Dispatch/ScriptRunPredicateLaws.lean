module

public import Belay.Sqlite.Model.Catalog.StoredCellLaws
public import Belay.Sqlite.Model.Execution.Claims.RunHoldsLaws
public import Belay.Sqlite.Model.Execution.State.Connection
public import Belay.Sqlite.Model.Execution.State.ScriptRunAllLaws
public import Belay.Sqlite.Model.Mutation.Ddl.ResolverCertificateLaws
public import Belay.Sqlite.Model.Mutation.Exec -- shake: keep
public import Belay.Sqlite.Model.Resolution.Scope.TracedLaws
import Belay.Sqlite.Model.Mutation.Ddl.ResolveStatementFactsLaws
import Belay.Sqlite.Model.Mutation.Ddl.StatementConditionLaws
import all Belay.Sqlite.Model.Execution.Claims.ForeignKeyRunLaws
import all Belay.Sqlite.Model.Execution.Claims.RunHoldsLaws
import all Belay.Sqlite.Model.Execution.Dispatch.OutputSemantics
import all Belay.Sqlite.Model.Execution.Dispatch.ScriptRun
import all Belay.Sqlite.Model.Execution.Dispatch.StepSemantics
import all Belay.Sqlite.Model.Execution.Dispatch.ValidAtomsLaws
import all Belay.Sqlite.Model.Execution.Frame.AdmittedStatementKeepsLaws
import all Belay.Sqlite.Model.Execution.State.Connection
import all Belay.Sqlite.Model.Execution.State.Output
import all Belay.Sqlite.Model.Execution.State.ScriptRunAllLaws
import all Belay.Sqlite.Model.Execution.State.SqlState

public section

set_option doc.verso true

/-! The condition "the catalog after the statement is valid" for a statement that {lit}`runScriptFrom`
resolves (ADR 0022, D3, slice 4). The state of the resolver is made from the state of the connection
({lit}`Connection.resolveState`): the catalog of its database and the catalog of its snapshot. So a connection
whose database and snapshot have a valid catalog has a valid resolution state, and the fact of the resolver
({lit}`resolveStatement_applyCatalog_valid`) gives the condition of the statement theorems of the Admitted
atoms. -/

namespace Belay.Sqlite.Model

/-- For every limits and connection: if the state of the connection satisfies {name}`SqlState.Holds` for
{name}`Database.CatalogSupported` (the catalog of its database, and of its snapshot when a transaction is open,
is valid under the limits), then its resolution state ({name}`Connection.resolveState`) is valid under the
limits ({name}`ResolveState.Valid`). Proof sketch: the resolution state has the catalog of the database and
the catalog of the snapshot. -/
theorem Connection.resolveState_valid {limits : Limits} {connection : Connection}
    (holds : connection.state.Holds (Database.CatalogSupported limits)) : connection.resolveState.Valid limits := by
  rw [ResolveState.valid_iff]
  exact ⟨holds.1, fun saved same => by
    obtain ⟨snapshot, found, rfl⟩ := Option.map_eq_some_iff.mp same
    exact holds.2 snapshot found⟩

/-- For every context in execution mode with the limits, connection, statement and resolution: if the state of
the connection satisfies {name}`SqlState.Holds` for {name}`Database.CatalogSupported` under the limits and
{name}`resolveStatement` resolves the statement over the connection, the resolved statement meets
{name}`Resolved.Statement.AppliedValid` on the database of the connection: the catalog after it is valid under
the limits. Proof sketch: {name}`resolveStatement_applyCatalog_valid` for the resolution state, which is valid
({name}`Connection.resolveState_valid`) and has the catalog of the database. -/
theorem resolveStatement_appliedValid {limits : Limits} (context : ResolveContext)
    (execution : context.mode = .execution) (same : context.profile.limits = limits) {connection : Connection}
    (holds : connection.state.Holds (Database.CatalogSupported limits)) {statement : Syntax.Statement}
    {resolved : Resolved.Statement} {after : ResolveState}
    (ok : resolveStatement context connection.resolveState statement = .ok (resolved, after)) :
    resolved.AppliedValid limits connection.state.database := by
  subst same
  exact resolveStatement_applyCatalog_valid context connection.resolveState after statement resolved execution
    (connection.resolveState_valid holds) ok

/-! Resolver- and invariant-derived obligations use the same preservation induction as
explicit obligations. Canonical runs follow by membership in all complete executions. -/

variable {property : Database → Prop} {condition : StatementCondition}

/-- For every preservation rule, context and optional clock: if every step on an invariant state
meets its actual-input condition, every complete execution from an invariant state preserves the
property on the database and snapshot. Failed gates and ended suffixes impose no condition.
Proof sketch: construct guarded obligations with {name}`ScriptConditionsWith.of_invariant`, then
apply the common all-execution theorem. -/
theorem runScriptAllFrom_holds_derived (keeps : StatementKeeps property condition) (context : ResolveContext)
    (clock : Option Clock)
    (derive : ∀ index connection statement parameters, connection.state.Holds property →
      ScriptStepCondition condition context clock index connection statement parameters)
    (index : Nat) {connection : Connection} (script : List (Syntax.Statement × List Value))
    (holds : connection.state.Holds property) :
    ∀ run ∈ runScriptAllFrom context clock index connection script, run.connection.state.Holds property :=
  runScriptAllFrom_holds keeps context clock index script holds
    (ScriptConditionsWith.of_invariant context clock derive index connection script)

/-- Under the same invariant-derived step obligations, the canonical run preserves the property
on its database and snapshot. Proof sketch: use membership in all complete executions. -/
theorem runScriptFrom_holds_derived (keeps : StatementKeeps property condition) (context : ResolveContext)
    (clock : Option Clock)
    (derive : ∀ index connection statement parameters, connection.state.Holds property →
      ScriptStepCondition condition context clock index connection statement parameters)
    (index : Nat) {connection : Connection} (script : List (Syntax.Statement × List Value))
    (holds : connection.state.Holds property) :
    (runScriptFrom context clock index connection script).connection.state.Holds property :=
  runScriptAllFrom_holds_derived keeps context clock derive index script holds _
    (runScriptFrom_mem_runScriptAllFrom context clock index connection script)

/-! A generic surface run law for an admitted database with an additional invariant.
A caller supplies preservation evidence and derives its condition from admission and
the resolver's applied-catalog and schema-link facts. -/

/-- The run theorem of {name}`runScriptAllFrom` for an atom of slices 2 and 3, for every statement theorem and
every way to give its condition. For every profile, atom and condition: if the statement theorem holds
({name}`StatementKeeps`), and for every clock, counters and parameters an admitted database gives the condition for each statement whose applied
catalog is valid, whose raw run is ready, and that meets {name}`Resolved.Statement.SchemaLink`, then for every context in execution mode with
the limits of the profile, clock, index, connection and statements with their values: if the state of the
connection satisfies {name}`SqlState.Holds` for {name}`Database.AdmittedWith` the atom, the state of the
connection of every complete execution of the script satisfies it. Proof sketch: {name}`runScriptAllFrom_holds_derived` for the conjunction of
{name}`admitted_statementKeeps` and the statement theorem of the atom; the resolver gives the validity of the
catalog after the statement ({name}`resolveStatement_appliedValid`) and the link
({name}`resolveStatement_certificate`). -/
theorem runScriptAllFrom_admittedWith {profile : Profile} {atom : Database → Prop}
    {condition : StatementCondition} (keeps : StatementKeeps atom condition)
    (derive : ∀ (value : Int) (counters : Counters) (parameters : List Value)
      (database : Database) (statement : Resolved.Statement), database.Admitted profile →
      statement.AppliedValid profile.limits database → statement.SchemaLink database.catalog →
        (runStatement value counters parameters statement database).ready = true →
        condition value counters parameters statement database)
    (context : ResolveContext) (clock : Option Clock) (index : Nat) {connection : Connection}
    (script : List (Syntax.Statement × List Value)) (execution : context.mode = .execution)
    (same : context.profile.limits = profile.limits)
    (holds : connection.state.Holds (Database.AdmittedWith profile atom)) :
    ∀ run ∈ runScriptAllFrom context clock index connection script, run.connection.state.Holds (Database.AdmittedWith profile atom) :=
  runScriptAllFrom_holds_derived ((admitted_statementKeeps profile).and keeps) context clock
    (fun _ _ _ _ keep _ _ _ ok _ ready =>
      have applied := resolveStatement_appliedValid context execution same (keep.mono fun _ h => h.1.catalogSupported) ok
      ⟨⟨applied, (Bool.and_eq_true_iff.mp ready).1⟩, derive _ _ _ _ _ keep.1.1 applied
        ((resolveStatement_certificate context _ _ _ _ ok).link profile.limits (same ▸ keep.1.1.catalogSupported))
        (Bool.and_eq_true_iff.mp ready).1⟩) index script holds

/-- For every clock, counters, parameters, statement, target database and read image, assume
the database is valid for the profile, the applied catalog is valid under its limits, the
statement has the schema link to the target catalog and the run is ready. Each effect of
{name}`runStatement` preserves {name}`Database.Valid` on success and on a constraint FAIL.
Other errors require nothing of their effect database. The read image can contain sources
from several schemas. It needs no validity premise.

Proof sketch: use the same read image for admission and the four constraint atoms. Derive
the atom conditions from the link and combine both results for each retained database. -/
theorem runStatement_valid_withSource {profile : Profile} (clock : Int) (counters : Counters)
    (parameters : List Value) (statement : Resolved.Statement) {database sourceImage : Database}
    (valid : database.Valid profile) (applied : statement.AppliedValid profile.limits database)
    (link : statement.SchemaLink database.catalog)
    (ready : (runStatement clock counters parameters statement database none sourceImage).ready = true) :
    ∀ effect ∈ (runStatement clock counters parameters statement database none sourceImage).effects,
      effect.Satisfies (Database.Valid profile) := by
  intro effect member after kept
  have input := Database.valid_iff.mp valid
  exact Database.valid_iff.mpr
    ⟨admitted_statementKeeps profile (fun _ => sourceImage) clock counters parameters statement database
      input.1 ⟨applied, ready⟩ effect member after kept,
     constraintAtoms_statementKeeps (fun _ => sourceImage) clock counters parameters statement database
      input.2 (statement.atomsCondition_of_link input.1 applied link) effect member after kept⟩

/-! Runs preserve the validity of a connection's database and transaction snapshot
(ADR 0022, D3, slice 4). The context is in execution mode and uses the profile's limits.
The script theorem covers every statement list; the single-step theorem covers every
step that continues to another connection. -/

/-- The corollary of the run theorems for {name}`runScriptAllFrom`. For every profile, context in execution mode
with the limits of the profile ({lit}`context.profile.limits = profile.limits`), clock, index, connection and
statements with their values: if the state of the connection satisfies {name}`SqlState.Holds` for
{name}`Database.Valid` (its database, and its snapshot when a transaction is open), the state of the
connection of every complete execution of the script ({lit}`run.connection.state`) satisfies it. It has no hypothesis on the
statements of the script: a CREATE INDEX, an ADD COLUMN, a DROP, a write that cascades, a trigger and a ROLLBACK all keep the
database valid. Proof sketch: apply {name}`runScriptAllFrom_admittedWith` to
{name}`constraintAtoms_statementKeeps`, derive its conditions from admission and the resolver link,
and use {name}`Database.valid_iff` for the start state and the end state. -/
theorem runScriptAllFrom_valid {profile : Profile} (context : ResolveContext) (clock : Option Clock) (index : Nat)
    {connection : Connection} (script : List (Syntax.Statement × List Value))
    (execution : context.mode = .execution) (same : context.profile.limits = profile.limits)
    (holds : connection.state.Holds (Database.Valid profile)) :
    ∀ run ∈ runScriptAllFrom context clock index connection script, run.connection.state.Holds (Database.Valid profile) :=
  fun run member =>
    (runScriptAllFrom_admittedWith constraintAtoms_statementKeeps
      (fun _ _ _ _ statement admitted applied link _ => statement.atomsCondition_of_link admitted applied link)
      context clock index script execution same
      (holds.mono fun _ valid => Database.valid_iff.mp valid) run member).mono fun _ atoms => Database.valid_iff.mpr atoms

/-- The corollary of the run theorems for one statement ({name}`runScriptStep`).
For every profile, context in execution mode with the limits of the profile, clock, index,
connection, statement and values: if the state of the connection satisfies {name}`SqlState.Holds` for
{name}`Database.Valid`, the state of the next connection of every execution of the step
({name}`RunStep.executions`) satisfies it. A step that ends the run has no execution. Proof sketch:
{name}`runScriptAllFrom_valid` for the script of the statement, whose executions are the executions of the
step followed by the empty script. -/
theorem runScriptStep_valid {profile : Profile} (context : ResolveContext) (clock : Option Clock) (index : Nat)
    {connection : Connection} (statement : Syntax.Statement) (values : List Value)
    (execution : context.mode = .execution) (same : context.profile.limits = profile.limits)
    (holds : connection.state.Holds (Database.Valid profile)) :
    ∀ found ∈ (runScriptStep context clock index connection statement values).executions,
      found.next.state.Holds (Database.Valid profile) := by
  have kept := runScriptAllFrom_valid context clock index [(statement, values)] execution same holds
  intro found member
  cases step : runScriptStep context clock index connection statement values with
  | ended _ => simp [step, RunStep.executions] at member
  | continued output next others =>
    exact kept { outputs := [found.output], connection := found.next }
      (by simp only [runScriptAllFrom, runScriptAllWith, step]
          exact List.mem_flatMap.2 ⟨found, by simpa [step] using member, List.mem_map.2 ⟨⟨[], found.next⟩, by simp, rfl⟩⟩)

end Belay.Sqlite.Model
