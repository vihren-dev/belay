module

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
        (insertProduction_valid clock _ parameters target cells clauses returning algorithm subqueries
          _ connection.state.database table lookup source holds.1 plain (Bool.and_eq_true_iff.mpr json) main) ok
    · contradiction

/-- For every profile, index, bindings, connection, resolved statement,
resolution state and clock, if the connection is valid then every successful
entry in {name}`incompleteAttempts` leaves a valid state. Proof sketch:
only INSERT from a query without rules can supply a witness. Extract its
source order and use {name}`insertOrderAttempt_valid`. -/
theorem incompleteAttempts_valid {profile : Profile} (index : Nat) (parameters : List Value)
    (connection : Connection) (stmt : Resolved.Statement) (after : ResolveState) (clock : Int)
    (holds : connection.state.Holds (Database.Valid profile)) {found : StatementExecution.Traced}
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
  all_goals contradiction

/-- For every profile, context, clock, step index, connection, statement and
bindings, if the connection is valid, every member of {name}`partialExecutions`
leaves a valid state. Proof sketch: only an incomplete run emits entries.
Invert the filtering of gaps and apply {name}`incompleteAttempts_valid`. -/
theorem partialExecutions_valid {profile : Profile} (context : ResolveContext) (clock : Option Clock)
    (index : Nat) {connection : Connection} (statement : Syntax.Statement) (parameters : List Value)
    (holds : connection.state.Holds (Database.Valid profile)) :
    ∀ found ∈ partialExecutions context clock index connection statement parameters,
      found.next.state.Holds (Database.Valid profile) := by
  intro found member
  unfold partialExecutions runScriptStepWith at member
  repeat' first | contradiction | split at member | dsimp only at member
  obtain ⟨attempt, included, same⟩ := List.mem_filterMap.mp member
  cases attempt with
  | error => contradiction
  | ok traced =>
    have eq : traced.execution = found := Option.some.inj same
    subst found
    exact incompleteAttempts_valid _ _ _ _ _ _ holds included

/-- For every context, clock, index, connection and bindings, statements
outside INSERT from a query have no {name}`partialExecutions`.
Proof sketch: resolution preserves exclusion of this statement form.
Only this form contributes incomplete attempts. -/
theorem partialExecutions_single (ctx : ResolveContext) (clock : Option Clock) (index : Nat)
    (conn : Connection) (stmt : Syntax.Statement) (args : List Value)
    (single : stmt.isInsertSelect = false) :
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
  all_goals rfl

end Belay.Sqlite.Model
