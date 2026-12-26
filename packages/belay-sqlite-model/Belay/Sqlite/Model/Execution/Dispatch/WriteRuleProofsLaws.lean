module

public import Belay.Sqlite.Model.Execution.Dispatch.ConnectionStep
public import Belay.Sqlite.Model.Execution.Dispatch.OutputSemantics
public import Belay.Sqlite.Model.Execution.Dispatch.ScriptExecution
public import Belay.Sqlite.Model.Execution.Dispatch.ScriptRun
public import Belay.Sqlite.Model.Execution.Dispatch.StepSemantics
public import Belay.Sqlite.Model.Execution.Dispatch.WriteExecution
public import Belay.Sqlite.Model.Execution.State.Output
public import Belay.Sqlite.Model.Execution.State.SqlState
public import Belay.Sqlite.Model.Query.Exec -- shake: keep
import Belay.Sqlite.Model.Mutation.Writes.UpsertRowLaws
import all Belay.Sqlite.Model.Execution.Dispatch.ConnectionStep
import all Belay.Sqlite.Model.Execution.Dispatch.InsertSelectAlternativesLaws
import all Belay.Sqlite.Model.Execution.Dispatch.OutputSemantics
import all Belay.Sqlite.Model.Execution.Dispatch.PlainInsertLaws
import all Belay.Sqlite.Model.Execution.Dispatch.ScriptExecution
import all Belay.Sqlite.Model.Execution.Dispatch.ScriptRun
import all Belay.Sqlite.Model.Execution.Dispatch.StatementReadinessLaws
import all Belay.Sqlite.Model.Execution.Dispatch.StepSemantics
import all Belay.Sqlite.Model.Execution.Dispatch.SuccessfulScriptEffectsLaws
import all Belay.Sqlite.Model.Execution.Dispatch.WriteExecution
import all Belay.Sqlite.Model.Execution.State.Connection
import all Belay.Sqlite.Model.Execution.State.Output
import all Belay.Sqlite.Model.Execution.State.SqlState
import all Belay.Sqlite.Model.Execution.State.StatementExecutionLaws

public section

set_option doc.verso true

/-! The resolved row-by-row INSERT with conflict handling, without write rules or RETURNING. -/

namespace Belay.Sqlite.Model

/-- The connection after a failed write, with its counts. FAIL preserves the database
reached before the failing row. ROLLBACK restores an open snapshot. Other errors
retain the starting database and transaction, as in {name}`SqlState.publish`. -/
def Connection.afterWriteError (connection : Connection) (index : Nat) (reason : ExecutionError)
    (reached : Database) (counts : Counts) : Connection :=
  connection.afterError connection.resolveState counts
    (connection.state.failed index reason (if reason = .constraintFail then reached else connection.state.database))

/-- A missing clock or unknown counter ends the run. A missing target or unsupported
row, expression or conflict clause ends it as unmodeled. A successful row sequence
stores its final table, applies its counts and reports the number of changes.
An unmodeled row error ends the run. Each SQLite refusal reports its primary code
and applies the count and transaction semantics of the conflict algorithm. The
statement has one execution. Proof sketch: reduce the step at the resolved UPSERT
and split the support check and the summary of the row sequence. -/
@[step_rule] theorem runScriptStep_plainUpsert_eq {context : ResolveContext} {clock : Option Clock} {index : Nat}
    {connection : Connection} {statement : Syntax.Statement} {parameters : List Value} {after : ResolveState}
    {target : Nat} {rows : List (List Resolved.Cell)} {clauses : List Resolved.ConflictClause}
    {algorithm : Option ConflictAlgorithm} {subqueries : List Resolved.Query}
    (found : resolveStatement context connection.resolveState statement =
      .ok (.upsert target rows clauses [] algorithm subqueries none, after)) :
    runScriptStep context clock index connection statement parameters =
      let resolved := Resolved.Statement.upsert target rows clauses [] algorithm subqueries none
      match statementClock clock index resolved with
      | none => .ended clockUnmodeled
      | some value => match connection.state.counters.firstUnknown resolved.counterReads with
        | some kind => .ended (counterUnknownReason kind)
        | none =>
          let db := connection.state.database
          match db.table target with
          | none => .ended unmodeledHere
          | some table =>
            let eval := Resolved.statementContext value (connection.state.counters.view resolved.counterReads)
              parameters db subqueries
            let keys := db.keys target table
            let values := Resolved.rowsAt eval table.shape.columns rows
            let steps := LiteralData.upsertSteps eval keys (db.catalog.writePolicy target table.shape algorithm)
              clauses table values
            if LiteralData.upsertReady keys table clauses values steps && Resolved.subqueriesPlain subqueries &&
                Resolved.cellsReady eval rows && (LiteralData.upsertIndexReady connection.state.database.catalog target table clauses && upsertJsonReady clauses []) then
              match LiteralData.upsertSummary table steps with
              | .ok (result, _) =>
                let counts := LiteralData.upsertCounts keys clauses table.shape steps none
                .continued (.done (counts.changes.getD 0)) (connection.afterWrite (db.setRows target result.rows) counts) []
              | .error (reason, reached, _) =>
                let counts := LiteralData.upsertCounts keys clauses table.shape steps (some reason)
                if reason = .unmodeled then .ended unmodeledHere
                else .continued (.error reason.primaryCode)
                  (connection.afterWriteError index reason (db.setRows target reached.rows) counts) []
            else .ended unmodeledHere := by
  have ordinary : (Resolved.Statement.upsert target rows clauses [] algorithm subqueries none).isControl = false := by
    rw [Resolved.Statement.isControl_eq]
  have same := (resolveStatement_certificate context connection.resolveState after statement _ found).after
  rw [ResolveState.after_of_isControl connection.resolveState ordinary] at same
  simp only [runScriptStep, runScriptStepWith, found]
  cases timed : statementClock clock index (Resolved.Statement.upsert target rows clauses [] algorithm subqueries none) with
  | none => rfl
  | some value =>
    cases known : connection.state.counters.firstUnknown (Resolved.Statement.upsert target rows clauses [] algorithm subqueries none).counterReads with
    | some kind => rfl
    | none =>
      simp only [known, ranScriptStep, advanceRun_ordinary index _ connection.state _ ordinary, SqlState.statementRun,
        runStatement, Option.isNone_none, Bool.and_true]
      cases located : connection.state.database.table target with
      | none => simp [-and_true, SqlState.publish, SqlTransition.counted, Output.ofStep, haltError_failed]
      | some table =>
        simp only [StatementRun.withKeys, Option.map_none, StatementExecution.ofAlternatives, List.mapM_nil, Except.map, pure, Except.pure, List.map_nil]
        generalize evalEq : Resolved.statementContext value (connection.state.counters.view
          (Resolved.Statement.upsert target rows clauses [] algorithm subqueries none).counterReads)
          parameters connection.state.database subqueries = eval
        generalize stepsEq : LiteralData.upsertSteps eval (connection.state.database.keys target table)
          (connection.state.database.catalog.writePolicy target table.shape algorithm) clauses table
          (Resolved.rowsAt eval table.shape.columns rows) = steps
        generalize (LiteralData.upsertReady (connection.state.database.keys target table) table clauses
          (Resolved.rowsAt eval table.shape.columns rows) steps && Resolved.subqueriesPlain subqueries &&
          Resolved.cellsReady eval rows && (LiteralData.upsertIndexReady connection.state.database.catalog target table clauses && upsertJsonReady clauses [])) = ready
        cases ready <;> simp only [Bool.not_false, ite_true, Bool.false_eq_true, ite_false, Bool.not_true]
        cases outcome : LiteralData.upsertSummary table steps with
        | ok pair =>
          obtain ⟨result, written⟩ := pair
          simp [-and_true, SqlState.publish, SqlTransition.counted, Output.ofStep, haltError, statementOutput,
            LiteralData.upsertRun_eq, Resolved.Statement.returnsRows, RunStep.withOthers,
            Connection.afterStep, Connection.afterWrite, Connection.resolveState, *]
          rfl
        | error failure =>
          obtain ⟨reason, reached, written⟩ := failure
          cases reason <;> simp [-and_true, SqlState.publish, SqlTransition.counted, Output.ofStep, haltError_failed,
            RunStep.withOthers, Connection.afterStep, Connection.afterWriteError,
            Connection.resolveState, *] <;> first | rfl | exact ⟨rfl, trivial⟩

/-! Shared proof obligations for the clock, counters and the one execution of an ordinary write. -/

/-- For every resolution, the missing clock and first unknown counter end the step with their
reasons. It suffices to compute the remaining result at each clock value with known counters.
Proof sketch: reduce the step at the given resolution and take the two guards in order. -/
theorem runScriptStep_of_clock_counter {context : ResolveContext} {clock : Option Clock} {index : Nat}
    {connection : Connection} {statement : Syntax.Statement} {parameters : List Value}
    {resolved : Resolved.Statement} {after : ResolveState} {rest : Int → RunStep}
    (found : resolveStatement context connection.resolveState statement = .ok (resolved, after))
    (compute : ∀ value, connection.state.counters.firstUnknown resolved.counterReads = none →
      let run := connection.state.statementRun value parameters resolved
      (if run.ready then ranScriptStep index parameters connection resolved after value run
        (advanceRun index resolved connection.state run) else .ended unmodeledHere) = rest value) :
    runScriptStep context clock index connection statement parameters =
      match statementClock clock index resolved with
      | none => .ended clockUnmodeled
      | some value => match connection.state.counters.firstUnknown resolved.counterReads with
        | some kind => .ended (counterUnknownReason kind)
        | none => rest value := by
  simp only [runScriptStep, runScriptStepWith, found]
  cases statementClock clock index resolved with
  | none => rfl
  | some value =>
    cases known : connection.state.counters.firstUnknown resolved.counterReads with
    | some => rfl
    | none =>
      have result := compute value known
      cases ready : (connection.state.statementRun value parameters resolved).ready <;> simpa [ready] using result

/-- An ordinary write with one execution, a post-resolution state differing only by application of its
catalog edit, installs its database and applies its counts on success. The proposed
output is modeled. For each successful effect, {name}`Output.ofStep` after advancing the run
gives that output. Its unmodeled effect ends the step. Each modeled refusal
gives the primary code and the connection selected by the conflict algorithm.
Proof sketch: a successful effect advances to the published state. A failed effect halts,
and the halted state's reason determines the output. -/
theorem ranScriptStep_write {index : Nat} {connection : Connection} {resolved : Resolved.Statement}
    {after : ResolveState} {value : Int} {parameters : List Value} {run : StatementRun} {output : Output}
    (ordinary : resolved.isControl = false)
    (same : after = { connection.resolveState with catalog := resolved.applyCatalog connection.resolveState.catalog })
    (single : run.alternatives = []) (observed : ∀ reason, output ≠ .unmodeled reason)
    (success : ∀ db, run.effect = .ok db →
      Output.ofStep value parameters resolved connection.state run (advanceRun index resolved connection.state run) = output) :
    ranScriptStep index parameters connection resolved after value run (advanceRun index resolved connection.state run) =
      match run.effect with
      | .ok db => .continued output (connection.afterWrite db run.counts) []
      | .error (reason, reached) => if reason = .unmodeled then .ended unmodeledHere else
        .continued (.error reason.primaryCode) (connection.afterWriteError index reason reached run.counts) [] := by
  have others := StatementExecution.ofAlternatives_of_single index parameters connection resolved after value single
  unfold ranScriptStep
  cases effect : run.effect with
  | ok db =>
    rw [success db effect, advanceRun_ordinary _ _ _ _ ordinary, effect, others]
    cases output <;> first | exact False.elim (observed _ rfl) | subst after; rfl
  | error pair =>
    obtain ⟨reason, reached⟩ := pair
    rw [advanceRun_ordinary _ _ _ _ ordinary, effect, others]
    cases reason <;> simp [Output.ofStep, SqlState.publish, SqlTransition.counted, haltError_failed,
      Except.map, RunStep.withOthers, Connection.afterStep, Connection.afterWriteError, same, Connection.resolveState] <;> rfl

/-- Suppose a statement resolves to a non-control operation outside the source writes that
can have alternative executions ({name}`Resolved.Statement.fromQuery`). At every clock value,
for any run and any database it can publish successfully, its output must equal the supplied
modeled output. For example, an INSERT with a trigger can supply its direct change count.
Compute {lit}`rest` from the raw run at each clock value. An unsupported run or unmodeled
error ends the step. A success publishes the database and counts. A modeled error applies
the conflict transition. Then a missing required clock or an unknown counter ends the
resolved step with its reason, and when both checks pass the step equals {lit}`rest`.
Proof sketch: apply {name}`runScriptStep_of_clock_counter` to the resolution and
{name}`ranScriptStep_write` to the single execution. -/
theorem runScriptStep_of_single_write {context : ResolveContext} {clock : Option Clock} {index : Nat}
    {connection : Connection} {statement : Syntax.Statement} {parameters : List Value}
    {resolved : Resolved.Statement} {after : ResolveState} {rest : Int → RunStep}
    (found : resolveStatement context connection.resolveState statement = .ok (resolved, after))
    (ordinary : resolved.isControl = false) (single : resolved.fromQuery = false)
    {output : Int → StatementRun → Output}
    (success : ∀ value run db, Output.ofStep value parameters resolved connection.state run
      ((connection.state.publish index (.ok db)).counted run.counts) = output value run)
    (modeled : ∀ value run reason, output value run ≠ .unmodeled reason)
    (compute : ∀ value,
      let run := runStatement value (connection.state.counters.view resolved.counterReads) parameters
        resolved connection.state.database
      (if run.ready then match run.effect with
        | .ok db => .continued (output value run) (connection.afterWrite db run.counts) []
        | .error (reason, reached) => if reason = .unmodeled then .ended unmodeledHere else
          .continued (.error reason.primaryCode) (connection.afterWriteError index reason reached run.counts) []
       else .ended unmodeledHere) = rest value) :
    runScriptStep context clock index connection statement parameters =
      match statementClock clock index resolved with
      | none => .ended clockUnmodeled
      | some value => match connection.state.counters.firstUnknown resolved.counterReads with
        | some kind => .ended (counterUnknownReason kind)
        | none => rest value := by
  apply runScriptStep_of_clock_counter found
  intro value known
  have same := (resolveStatement_certificate context connection.resolveState after statement _ found).after
  rw [ResolveState.after_of_isControl connection.resolveState ordinary] at same
  dsimp only
  rw [ranScriptStep_write ordinary same (connection.state.statementRun_alternatives value parameters resolved none single)
    (modeled value _) (fun db effect => by
      rw [advanceRun_ordinary _ _ _ _ ordinary, effect]
      exact success value _ db)]
  simpa only [SqlState.statementRun, known, Option.isNone_none, Bool.and_true] using compute value

end Belay.Sqlite.Model
