module

import all Belay.Sqlite.Model.Execution.Dispatch.MaterializeLaws
import all Belay.Sqlite.Model.Execution.Dispatch.SchemaWriteLaws
import all Belay.Sqlite.Model.Execution.Dispatch.StepSemantics

public import Belay.Sqlite.Model.Execution.Dispatch.Coverage
public import Belay.Sqlite.Model.Execution.Dispatch.ScriptRunPredicateLaws
import all Belay.Sqlite.Model.Execution.Frame.ScriptRunPositionsLaws
import all Belay.Sqlite.Model.Resolution.Write.SingleStatementLaws
import all Belay.Sqlite.Model.Resolution.Write.InsertQueries
import all Belay.Sqlite.Model.Mutation.Ddl.StatementConditionLaws
import all Belay.Sqlite.Model.Mutation.Ddl.ResolverCertificateLaws
import all Belay.Sqlite.Model.Resolution.Scope.Context
import all Belay.Sqlite.Model.Execution.Dispatch.InsertSelectOutcomeLaws
import all Belay.Sqlite.Model.Execution.Dispatch.OutputSemantics
import all Belay.Sqlite.Model.Execution.Dispatch.ScriptRun
import all Belay.Sqlite.Model.Execution.Dispatch.ScriptExecution
import all Belay.Sqlite.Model.Execution.State.SqlState
import all Belay.Sqlite.Model.Execution.State.StatementExecutionLaws
import all Belay.Sqlite.Model.Execution.Claims.ForeignKeyRunLaws
import all Belay.Sqlite.Model.Execution.Dispatch.Coverage

public section

set_option doc.verso true

namespace Belay.Sqlite.Model

/-- For any profile, step index, bindings, connection, statement, resolution state,
clock and alternative, if the connection and the effect preserve validity, every
successful {name}`StatementExecution.traceAlternative` leaves a valid state.
Proof sketch: unfold the output check. Carry validity through the transition,
the counter update and the connection update. -/
theorem StatementExecution.traceAlternative_valid {profile : Profile} (index : Nat)
    (parameters : List Value) (connection : Connection) (stmt : Resolved.Statement)
    (after : ResolveState) (clock : Int) (alt : StatementRun.Alternative)
    (holds : connection.state.Holds (Database.Valid profile))
    (valid : alt.effect.Satisfies (Database.Valid profile)) {found : StatementExecution.Traced}
    (ok : traceAlternative index parameters connection stmt after clock alt = .ok found) :
    found.execution.next.state.Holds (Database.Valid profile) := by
  have kept := Connection.afterStep_holds connection after alt.toRun.counts
    (SqlTransition.counted_holds alt.toRun.counts (advanceWith_holds index stmt holds valid))
  unfold traceAlternative ofRun at ok
  dsimp only at ok
  split at ok <;> cases ok <;> exact kept

/-- For every profile, clock, counters, bindings, target, cells, clauses,
returning columns, conflict algorithm, subqueries, database, read frame, target table
and production, a ready {name}`insertSelectOutcome` without triggers and
with plain subqueries and supported JSON preserves database validity.
Proof sketch: reduce the effect to an unchanged database or an equivalent
ready upsert and apply the ordinary statement validity theorem. -/
theorem insertProduction_valid {profile : Profile} (clock : Int) (counters : Counters)
    (parameters : List Value) (target : Nat) (cells : List Resolved.SourceCell)
    (clauses : List Resolved.ConflictClause) (returning : List (Resolved.Expr × String))
    (algorithm : Option ConflictAlgorithm) (subqueries : List Resolved.Query)
    (database frame : Database) (table : Table) (found : database.table target = some table)
    (production : SourceProduction) (valid : database.Valid profile)
    (plain : Resolved.subqueriesPlain subqueries = true)
    (json : (LiteralData.upsertIndexReady database.catalog target table clauses && upsertJsonReady clauses returning) = true)
    (ready : (insertSelectOutcome clock (Resolved.statementContext clock counters parameters frame subqueries)
      database target table cells clauses algorithm none subqueries.isEmpty production).ready = true) :
    (insertSelectOutcome clock (Resolved.statementContext clock counters parameters frame subqueries)
      database target table cells clauses algorithm none subqueries.isEmpty production).effect.Satisfies
      (Database.Valid profile) := by
  rcases insertSelectOutcome_cases (sourceImage := frame) clock counters parameters target cells
      clauses returning algorithm subqueries database table found subqueries.isEmpty production with
    ⟨_, kept⟩ | ⟨literals, same, imp⟩
  · rw [kept]
    exact Effect.satisfies_of_database valid rfl
  · rw [same]
    exact runStatement_valid_withSource clock counters parameters
      (.upsert target literals clauses returning algorithm subqueries none) valid
      (Database.valid_iff.mp valid).1.catalogSupported True.intro
      (imp ready plain json) _ (StatementRun.effect_mem_effects _)

/-- For every profile, index, bindings, connection, resolution state, clock,
target, source cells, query, clauses, returning columns, conflict algorithm,
subqueries, target table and production attempt, a successful
{name}`insertOrderAttempt` from a valid connection preserves validity.
Proof sketch: discard the missing and unready cases. Use the production
and transition laws on the selected order alone. -/
theorem insertOrderAttempt_valid {profile : Profile} (index : Nat) (parameters : List Value)
    (connection : Connection) (after : ResolveState) (clock : Int) (target : Nat)
    (cells : List Resolved.SourceCell) (query : Resolved.Query) (clauses : List Resolved.ConflictClause)
    (returning : List (Resolved.Expr × String)) (algorithm : Option ConflictAlgorithm)
    (subqueries : List Resolved.Query) (table : Table) (production : Option SourceProduction)
    (holds : connection.state.Holds (Database.Valid profile))
    (lookup : connection.state.database.table target = some table) {found : StatementExecution.Traced}
    (ok : insertOrderAttempt connection.state.database
      (fun s => StatementExecution.traceAlternative index parameters connection s after clock)
      parameters connection clock target cells query clauses
      returning algorithm subqueries table production = .ok found) :
    found.execution.next.state.Holds (Database.Valid profile) := by
  cases production with
  | none => contradiction
  | some source =>
    simp only [insertOrderAttempt] at ok
    split at ok
    · rename_i ready
      simp only [Bool.and_eq_true] at ready
      obtain ⟨⟨⟨⟨main, _⟩, plain⟩, _⟩, json⟩ := ready
      exact StatementExecution.traceAlternative_valid _ _ _ _ _ _ _ holds
        (insertProduction_valid clock _ parameters target _ clauses returning algorithm subqueries
          _ connection.state.database table lookup source holds.1 plain (Bool.and_eq_true_iff.mpr json) main) ok
    · contradiction

/-- For any profile, clock reading, counters, bindings, database, read
frame and resolved CREATE TABLE AS SELECT, suppose the database satisfies
{name}`Database.Valid` for the profile and applying the statement to its
catalog gives a valid catalog under the profile limits
({name}`Resolved.Statement.AppliedValid`). For every effect of
{name}`runStatement` with that frame and no initial database,
{name}`Effect.Satisfies` requires the following.

* A successful database is valid for the profile.
* A database retained on a constraint FAIL would also have to be valid.
  This case cannot occur for a materialization.
* Other errors impose no condition.

Proof sketch: ordinary creation at the resolved name preserves validity.
Apply the checked write law to the new store. A failed source installs
nothing. -/
theorem materialization_valid {profile : Profile} {clock : Int} {counters : Counters}
    {parameters : List Value} {target : Nat} {name : Identifier} {shape : CatalogTable}
    {flexible : List Bool} {query : Resolved.Query} {subqueries : List Resolved.Query}
    {database frame : Database} {effect : Effect}
    (valid : database.Valid profile)
    (applied : (Resolved.Statement.createTableAs target name shape flexible query subqueries).AppliedValid
      profile.limits database)
    (member : effect ∈ (runStatement clock counters parameters
      (.createTableAs target name shape flexible query subqueries) database none frame).effects) :
    effect.Satisfies (Database.Valid profile) := by
  refine materialized_satisfies (property := Database.Valid profile) member ?_
  intro after copy
  apply copy.preserve (validWriteLaws profile)
  apply copy.created (clock := clock) (counters := counters) (parameters := parameters)
    (initial := none) (image := frame) (images := none)
  apply runStatement_valid_withSource clock counters parameters (.createTable target name shape) (sourceImage := frame) valid
  · simpa only [Resolved.Statement.AppliedValid, Resolved.Statement.applyCatalog_eq] using applied
  · exact copy.position
  · rfl
  · exact StatementRun.effect_mem_effects _

/-- For every profile, index, bindings, connection, resolved statement,
subsequent resolution state and clock reading, assume both conditions.

* The visible database and any saved database satisfy {name}`Database.Valid`
  for the profile.
* The statement satisfies {name}`Resolved.Statement.AppliedValid` on the
  visible database under the profile limits.

For each successful trace in {name}`incompleteAttempts`, the next visible
database and any saved database are valid for that profile. Error entries
and an empty list impose no condition.

Proof sketch: for CREATE TABLE AS SELECT use {name}`materialization_valid`.
For a rule-free INSERT, extract its source order and use
{name}`insertOrderAttempt_valid`. -/
theorem incompleteAttempts_valid {profile : Profile} (index : Nat) (parameters : List Value)
    (connection : Connection) (stmt : Resolved.Statement) (after : ResolveState) (clock : Int)
    (holds : connection.state.Holds (Database.Valid profile)) {found : StatementExecution.Traced}
    (applied : stmt.AppliedValid profile.limits connection.state.database)
    (member : .ok found ∈ incompleteAttempts index parameters connection stmt after clock) :
    found.execution.next.state.Holds (Database.Valid profile) := by
  unfold incompleteAttempts incompleteAttemptsWith at member
  split at member
  · dsimp only at member
    split at member
    · rename_i table orders lookup _
      obtain ⟨source, _, ok⟩ := List.mem_map.mp member
      exact insertOrderAttempt_valid _ _ _ _ _ _ _ _ _ _ _ _ table source holds lookup ok
    · contradiction
  · obtain ⟨effect, listed, ok⟩ := List.mem_map.mp member
    exact StatementExecution.traceAlternative_valid _ _ _ _ _ _ _ holds
      (materialization_valid holds.1 applied (List.mem_filter.mp listed).1) ok
  all_goals contradiction

/-- For any context in execution mode, optional clock, step index,
connection, statement and bindings, assume the visible database and any
saved database satisfy {name}`Database.Valid` for the context profile.
For each member of {name}`partialExecutions`, the next visible database
and any saved database are valid for the same profile. An empty list
imposes no condition.

Proof sketch: only an incomplete run emits entries. Recover the catalog
validity premise from resolution in execution mode and apply
{name}`incompleteAttempts_valid` to the surviving traces. -/
theorem partialExecutions_valid (context : ResolveContext) (clock : Option Clock)
    (index : Nat) {connection : Connection} (statement : Syntax.Statement) (parameters : List Value)
    (execution : context.mode = .execution)
    (holds : connection.state.Holds (Database.Valid context.profile)) :
    ∀ found ∈ partialExecutions context clock index connection statement parameters,
      found.next.state.Holds (Database.Valid context.profile) := by
  intro found member
  unfold partialExecutions runScriptStepWith at member
  repeat' first | contradiction | split at member | dsimp only at member
  obtain ⟨attempt, included, same⟩ := List.mem_filterMap.mp member
  cases attempt with
  | error => contradiction
  | ok traced =>
    have eq : traced.execution = found := Option.some.inj same
    subst found
    apply incompleteAttempts_valid _ _ _ _ _ _ holds _ included
    exact resolveStatement_appliedValid context execution rfl
      (holds.mono fun _ h => h.1.catalogSupported) (by assumption)

/-- For every context, optional clock, index, connection, statement and
bindings, if {name}`Syntax.Statement.consumesQuery` is false, then
{name}`partialExecutions` is empty. The premise excludes both INSERT from
a query and CREATE TABLE AS SELECT.

Proof sketch: resolution excludes both forms that can contribute
incomplete attempts. All other forms give the empty list. -/
theorem partialExecutions_single (ctx : ResolveContext) (clock : Option Clock) (index : Nat)
    (conn : Connection) (stmt : Syntax.Statement) (args : List Value)
    (single : stmt.consumesQuery = false) :
    partialExecutions ctx clock index conn stmt args = [] := by
  unfold partialExecutions runScriptStepWith
  split
  · rfl
  · rename_i resolved after resolution
    have single' := resolveStatement_single ctx conn.resolveState after stmt resolved single resolution
    have empty (value : Int) : incompleteAttempts index args conn resolved after value = [] := by
      unfold incompleteAttempts incompleteAttemptsWith
      split
      · contradiction
      · contradiction
      all_goals rfl
    simp only [empty, List.filterMap_nil]
    repeat' first | rfl | split | dsimp only

/-- For any bindings, connection, resolved statement, resolution state,
value and alternative, projecting {name}`StatementExecution.traceAlternative`
to its execution erases the index. Proof sketch: the underlying step output
and connection ignore the failure position. Split the common output check. -/
theorem StatementExecution.traceAlternative_index (first second : Nat) (args : List Value)
    (conn : Connection) (stmt : Resolved.Statement) (after : ResolveState) (value : Int)
    (alt : StatementRun.Alternative) :
    (traceAlternative first args conn stmt after value alt).toOption.map Traced.execution =
    (traceAlternative second args conn stmt after value alt).toOption.map Traced.execution := by
  have same : ofRun args conn stmt after value alt.toRun (advanceRun second stmt conn.state alt.toRun) =
      ofRun args conn stmt after value alt.toRun (advanceRun first stmt conn.state alt.toRun) := by
    rw [advanceRun_atPosition first second]
    simp [ofRun]
  cases h : ofRun args conn stmt after value alt.toRun (advanceRun first stmt conn.state alt.toRun) <;>
    simp [traceAlternative, same, h, Except.map, Except.toOption]

/-- At any two indices with the same clock reading, for all contexts,
connections, statements and bindings, {name}`partialExecutions` is the same.
Proof sketch: the reading fixes the source orders. Failure positions are
erased when a transition is projected to a reply and connection. -/
theorem partialExecutions_index (ctx : ResolveContext) (clock : Option Clock) (first second : Nat)
    (conn : Connection) (stmt : Syntax.Statement) (args : List Value)
    (same : ∀ assignment ∈ clock, assignment first = assignment second) :
    partialExecutions ctx clock first conn stmt args = partialExecutions ctx clock second conn stmt args := by
  simp only [partialExecutions, runScriptStepWith, statementClock_index same]
  repeat' first | rfl | split | dsimp only
  unfold incompleteAttempts incompleteAttemptsWith
  split
  · dsimp only
    split
    · rw [List.filterMap_map, List.filterMap_map]
      congr 1
      funext production
      cases production with
      | none => rfl
      | some source =>
        simp only [Function.comp_apply, insertOrderAttempt]
        split
        · exact StatementExecution.traceAlternative_index first second _ _ _ _ _ _
        · rfl
    · rfl
  · rw [List.filterMap_map, List.filterMap_map]
    congr 1
    funext effect
    exact StatementExecution.traceAlternative_index first second _ _ _ _ _ _
  all_goals rfl

end Belay.Sqlite.Model
