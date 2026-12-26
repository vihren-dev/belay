module

public import Belay.Sqlite.Model.Execution.Dispatch.ConnectionStep
public import Belay.Sqlite.Model.Execution.Dispatch.ScriptRun
public import Belay.Sqlite.Model.Execution.Dispatch.StepSemantics
public import Belay.Sqlite.Model.Execution.Dispatch.WriteExecution
public import Belay.Sqlite.Model.Execution.State.Output
public import Belay.Sqlite.Model.Execution.State.SqlState
public import Belay.Sqlite.Model.Mutation.Exec
public import Belay.Sqlite.Model.Query.Exec
import Belay.Sqlite.Model.Catalog.TableMutationLaws
import Belay.Sqlite.Model.Mutation.Writes.AdmittedRowLaws
import all Belay.Sqlite.Model.Execution.Dispatch.ConnectionStep
import all Belay.Sqlite.Model.Execution.Dispatch.InsertSelectAlternativesLaws
import all Belay.Sqlite.Model.Execution.Dispatch.KeysUniqueWriteLaws
import all Belay.Sqlite.Model.Execution.Dispatch.OutputSemantics
import all Belay.Sqlite.Model.Execution.Dispatch.PlainInsertLaws
import all Belay.Sqlite.Model.Execution.Dispatch.ScriptExecution
import all Belay.Sqlite.Model.Execution.Dispatch.ScriptRun
import all Belay.Sqlite.Model.Execution.Dispatch.StepRuleProjectionsLaws
import all Belay.Sqlite.Model.Execution.Dispatch.StepSemantics
import all Belay.Sqlite.Model.Execution.Dispatch.SuccessfulScriptEffectsLaws
import all Belay.Sqlite.Model.Execution.Dispatch.WriteExecution
import all Belay.Sqlite.Model.Execution.Frame.ConnectionShelterLaws
import all Belay.Sqlite.Model.Execution.Frame.ConnectionStateLaws
import all Belay.Sqlite.Model.Execution.State.Connection
import all Belay.Sqlite.Model.Execution.State.Output
import all Belay.Sqlite.Model.Execution.State.SqlState

public section

set_option doc.verso true

/-! A successful UPDATE without write rules stores the computed rows. -/

namespace Belay.Sqlite.Model
open Resolved

/-- For every present table, assignment list, filter, returning list and
subquery list, a successful UPDATE without a foreign-key or trigger plan
stores exactly the rows computed by {name}`LiteralData.updated`. This states
the effect only; it does not assert that the statement passes its support
check or succeeds on every database. Proof sketch: success excludes the
alias-mismatch and constraint-failure branches, leaving the stored row list. -/
theorem runStatement_update_ok (clock : Int) (counters : Counters) (parameters : List Value)
    {database after : Database} {target : Nat} {table : Table}
    (assignments : List (Nat × Expr)) (filter : Option Expr)
    (returning : List (Expr × String)) (subqueries : List Query)
    (present : database.table target = some table)
    (success : (runStatement clock counters parameters
      (.update target assignments filter returning subqueries none) database).effect = .ok after) :
    after = database.setRows target
      (LiteralData.updated (statementContext clock counters parameters database subqueries)
        table assignments filter).rows := by
  exact updateOutcome_ok (by simpa only [runStatement, present, Option.map_none, StatementRun.withKeys] using success)

/-- Under the successful plain UPDATE assumptions of {name}`runStatement_update_ok`,
if the target has a storage slot, its resulting table is exactly the computed
updated table, including its unchanged schema. Proof sketch: the exact effect
stores those rows, and {name}`Database.table_setRows` identifies the table. -/
theorem table_after_update_ok (clock : Int) (counters : Counters) (parameters : List Value)
    {database after : Database} {target : Nat} {table : Table}
    (assignments : List (Nat × Expr)) (filter : Option Expr)
    (returning : List (Expr × String)) (subqueries : List Query)
    (present : database.table target = some table) (aligned : target < database.rows.length)
    (success : (runStatement clock counters parameters
      (.update target assignments filter returning subqueries none) database).effect = .ok after) :
    after.table target = some
      (LiteralData.updated (statementContext clock counters parameters database subqueries)
        table assignments filter) := by
  rw [runStatement_update_ok clock counters parameters assignments filter returning subqueries present success]
  rw [Database.table_setRows _ present aligned]
  congr 1
  have same := LiteralData.updated_shape (statementContext clock counters parameters database subqueries) table assignments filter
  generalize LiteralData.updated _ table assignments filter = updated at same ⊢
  cases updated
  simp_all only

/-! The exact step of an UPDATE statement without RETURNING or write rules. Its subqueries
may read the clock or a counter. The theorems {name}`Belay.Sqlite.Model.updateOutcome_ok` and
{name}`Belay.Sqlite.Model.updateOutcome_error` describe the database after success or failure. -/

/-- For every connection, clock, index and parameter list, if resolution from the connection gives
an UPDATE with any subqueries, no RETURNING columns and no write rules,
the step ends with {name}`clockUnmodeled` if the statement reads a missing clock. Otherwise the
first unknown counter that it reads ends the run with {name}`counterUnknownReason`. If both checks pass, a missing target table ends the run as unmodeled.
For a present table, failure of the support, subquery or JSON check ends the run as unmodeled. So does
a successful write whose key updates depend on row order. Otherwise an alias mismatch gives a datatype
error and a constraint failure gives a constraint error. Each keeps the database and
counts zero changes. A success stores the rows of {name}`LiteralData.updated` and reports and counts
the selected rows. Each continuing case has no further executions.
Proof sketch: specialize the step to its resolution. Split on the clock, counter read, table lookup
and readiness. Reduce the output and next connection for each remaining effect. -/
@[step_rule] theorem runScriptStep_plainUpdate_eq {context : ResolveContext} {clock : Option Clock} {index : Nat}
    {connection : Connection} {statement : Syntax.Statement} {parameters : List Value} {after : ResolveState}
    {target : Nat} {assignments : List (Nat × Resolved.Expr)} {filter : Option Resolved.Expr} {subqueries : List Resolved.Query}
    (found : resolveStatement context connection.resolveState statement =
      .ok (.update target assignments filter [] subqueries none, after)) :
    runScriptStep context clock index connection statement parameters =
      match statementClock clock index (.update target assignments filter [] subqueries none) with
      | none => .ended clockUnmodeled
      | some value =>
        let reads := (Resolved.Statement.update target assignments filter [] subqueries none).counterReads
        match connection.state.counters.firstUnknown reads with
        | some kind => .ended (counterUnknownReason kind)
        | none =>
          let database := connection.state.database
          match database.table target with
          | none => .ended unmodeledHere
          | some table =>
            let eval := Resolved.statementContext value (connection.state.counters.view reads) parameters database subqueries
            let changed := (table.scanRows.filter (LiteralData.selected eval filter)).length
            let keys := database.keys target table
            let result := LiteralData.updated eval table assignments filter
            let outcome := updateOutcome database target keys eval table assignments filter result
            if LiteralData.updateReady keys table assignments result && Resolved.subqueriesPlain subqueries &&
                (!LiteralData.riskyRewrite connection.state.database.catalog target table && updateJsonReady eval table assignments filter []) &&
                (!outcome.isOk || LiteralData.updateKeysOrderIndependent keys table.rows result.rows) then
              match outcome with
              | .ok _ => .continued (.done changed) (connection.afterWrite (database.setRows target result.rows)
                  { changes := some changed, total := changed }) []
              | .error (reason, _) => .continued (.error reason.primaryCode)
                  (connection.afterWrite database { changes := some 0 }) []
            else .ended unmodeledHere := by
  have ordinary : (Resolved.Statement.update target assignments filter [] subqueries none).isControl = false := by
    rw [Resolved.Statement.isControl_eq]
  have same := (resolveStatement_certificate context connection.resolveState after statement _ found).after
  rw [ResolveState.after_of_isControl connection.resolveState ordinary] at same
  simp only [runScriptStep, runScriptStepWith, found]
  cases timed : statementClock clock index (.update target assignments filter [] subqueries none) with
  | none => rfl
  | some value =>
    cases known : connection.state.counters.firstUnknown
        (Resolved.Statement.update target assignments filter [] subqueries none).counterReads with
    | some kind => rfl
    | none =>
      simp only [ranScriptStep, advanceRun_ordinary index _ connection.state _ ordinary, SqlState.statementRun,
        runStatement, known, Option.isNone_none, Bool.and_true]
      cases located : connection.state.database.table target with
      | none => simp [SqlState.publish, SqlTransition.counted, Output.ofStep, haltError_failed]
      | some table =>
        simp only [StatementRun.withKeys, Option.map_none, Option.isSome_none, Bool.false_or]
        generalize Resolved.statementContext value (connection.state.counters.view
          (Resolved.Statement.update target assignments filter [] subqueries none).counterReads) parameters connection.state.database
          subqueries = eval
        generalize heffect : updateOutcome connection.state.database target (connection.state.database.keys target table)
          eval table assignments filter (LiteralData.updated eval table assignments filter) = effect
        generalize hready : (LiteralData.updateReady (connection.state.database.keys target table) table assignments
          (LiteralData.updated eval table assignments filter) && Resolved.subqueriesPlain subqueries &&
          (!LiteralData.riskyRewrite connection.state.database.catalog target table && updateJsonReady eval table assignments filter []) && (!effect.isOk || LiteralData.updateKeysOrderIndependent
            (connection.state.database.keys target table) table.rows (LiteralData.updated eval table assignments filter).rows)) = ready
        cases ready
        · simp
        · simp only [Bool.not_true, Bool.false_eq_true, ite_false, ite_true]
          cases effect with
          | ok written =>
            obtain rfl := updateOutcome_ok heffect
            simp [SqlState.publish, SqlTransition.counted, Output.ofStep, haltError, statementOutput,
              located, Resolved.Statement.returnsRows, StatementExecution.ofAlternatives, RunStep.withOthers,
              Connection.afterStep, Connection.afterWrite, LiteralData.changedCounts, same, Connection.resolveState]
            rfl
          | error failure =>
            obtain ⟨reason, reached⟩ := failure
            obtain ⟨rfl, rfl | rfl⟩ := updateOutcome_error heffect <;>
              (simp [SqlState.publish, SqlTransition.counted, Output.ofStep, haltError_failed,
                StatementExecution.ofAlternatives, RunStep.withOthers, Connection.afterStep,
                Connection.afterError_failed, LiteralData.changedCounts, same, Connection.resolveState]
               rfl)

end Belay.Sqlite.Model
