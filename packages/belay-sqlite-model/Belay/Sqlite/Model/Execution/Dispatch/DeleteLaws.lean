module

public import Belay.Sqlite.Model.Execution.Dispatch.ConnectionStep
public import Belay.Sqlite.Model.Execution.Dispatch.OutputSemantics
public import Belay.Sqlite.Model.Execution.Dispatch.ScriptRun
public import Belay.Sqlite.Model.Execution.State.SqlState
public import Belay.Sqlite.Model.Mutation.Exec -- shake: keep
public import Belay.Sqlite.Model.Query.Exec -- shake: keep
import Belay.Sqlite.Model.Mutation.Writes.DerivedColumnRowLaws
import all Belay.Sqlite.Model.Execution.Dispatch.ConnectionStep
import all Belay.Sqlite.Model.Execution.Dispatch.InsertSelectAlternativesLaws
import all Belay.Sqlite.Model.Execution.Dispatch.OutputSemantics
import all Belay.Sqlite.Model.Execution.Dispatch.PlainInsertLaws
import all Belay.Sqlite.Model.Execution.Dispatch.ScriptExecution
import all Belay.Sqlite.Model.Execution.Dispatch.ScriptRun
import all Belay.Sqlite.Model.Execution.Dispatch.StepSemantics
import all Belay.Sqlite.Model.Execution.Dispatch.SuccessfulScriptEffectsLaws
import all Belay.Sqlite.Model.Execution.Dispatch.WriteExecution
import all Belay.Sqlite.Model.Execution.Dispatch.WriteRuleProofsLaws
import all Belay.Sqlite.Model.Execution.State.Connection
import all Belay.Sqlite.Model.Execution.State.Output
import all Belay.Sqlite.Model.Execution.State.SqlState

public section

set_option doc.verso true

/-! The exact step of a DELETE statement without RETURNING or write rules. Its subqueries
may read the clock or a counter. -/

namespace Belay.Sqlite.Model

/-- For every connection, clock, index and parameter list, if resolution from the connection gives
a DELETE with any subqueries, no RETURNING columns and no write rules,
the step ends with {name}`clockUnmodeled` if the statement reads a missing clock. Otherwise the
first unknown counter that it reads ends the run with {name}`counterUnknownReason`. If both checks pass, a missing target table ends the run as unmodeled.
For a present table, failure of the subquery or JSON check ends the run as unmodeled. Otherwise the
step stores the rows of {name}`LiteralData.deleted`, reports and counts the selected rows, and has
no further executions.
Proof sketch: specialize the step to its resolution. Split on the clock, counter read, table lookup
and readiness. Reduce the output and next connection for each remaining effect. -/
@[step_rule] theorem runScriptStep_plainDelete_eq {context : ResolveContext} {clock : Option Clock} {index : Nat}
    {connection : Connection} {statement : Syntax.Statement} {parameters : List Value} {after : ResolveState}
    {target : Nat} {filter : Option Resolved.Expr} {subqueries : List Resolved.Query}
    (found : resolveStatement context connection.resolveState statement =
      .ok (.delete target filter [] subqueries none, after)) :
    runScriptStep context clock index connection statement parameters =
      match statementClock clock index (.delete target filter [] subqueries none) with
      | none => .ended clockUnmodeled
      | some value =>
        let reads := (Resolved.Statement.delete target filter [] subqueries none).counterReads
        match connection.state.counters.firstUnknown reads with
        | some kind => .ended (counterUnknownReason kind)
        | none =>
          let database := connection.state.database
          match database.table target with
          | none => .ended unmodeledHere
          | some table =>
            let eval := Resolved.statementContext value (connection.state.counters.view reads) parameters database subqueries
            let changed := (table.scanRows.filter (LiteralData.selected eval filter)).length
            if Resolved.subqueriesPlain subqueries && deleteJsonReady eval table filter [] then
              .continued (.done changed) (connection.afterWrite
                (database.setRows target (LiteralData.deleted eval table filter).rows)
                { changes := some changed, total := changed }) []
            else .ended unmodeledHere := by
  have ordinary : (Resolved.Statement.delete target filter [] subqueries none).isControl = false := by
    rw [Resolved.Statement.isControl_eq]
  have same := (resolveStatement_certificate context connection.resolveState after statement _ found).after
  rw [ResolveState.after_of_isControl connection.resolveState ordinary] at same
  simp only [runScriptStep, runScriptStepWith, found]
  cases timed : statementClock clock index (.delete target filter [] subqueries none) with
  | none => rfl
  | some value =>
    cases known : connection.state.counters.firstUnknown
        (Resolved.Statement.delete target filter [] subqueries none).counterReads with
    | some kind => rfl
    | none =>
      simp only [ranScriptStep, advanceRun_ordinary index _ connection.state _ ordinary, SqlState.statementRun,
        runStatement, known, Option.isNone_none, Bool.and_true]
      cases located : connection.state.database.table target with
      | none => simp [SqlState.publish, SqlTransition.counted, Output.ofStep, haltError_failed]
      | some table =>
        simp only [StatementRun.withKeys, Option.map_none]
        generalize Resolved.statementContext value (connection.state.counters.view
          (Resolved.Statement.delete target filter [] subqueries none).counterReads) parameters connection.state.database
          subqueries = eval
        by_cases ready : (Resolved.subqueriesPlain subqueries && deleteJsonReady eval table filter []) = true
        · simp only [ready, Bool.not_true, Bool.false_eq_true, ite_false, ite_true]
          simp [SqlState.publish, SqlTransition.counted, Output.ofStep, haltError, statementOutput,
            located, Resolved.Statement.returnsRows, StatementExecution.ofAlternatives, RunStep.withOthers,
            Connection.afterStep, Connection.afterWrite, LiteralData.changedCounts, same, Connection.resolveState]
          rfl
        · simp only [Bool.not_eq_true] at ready
          simp [ready]

/-! A plain DELETE can run when it has its clock and counters and its filter is safe on the
stored rows and the empty row. These laws discharge the checks in the plain DELETE step rule. -/

namespace PlainDeleteCoverage

/-- A DELETE without RETURNING passes the filter check if the filter is safe on the empty
row and on every stored row. Proof sketch: unfold the readiness check and apply
the supplied safety condition to every row. -/
theorem ready_of_rows {ctx : Resolved.EvalContext} {table : Table} {filter : Option Resolved.Expr}
    (safe : ∀ row ∈ [] :: table.rows.map Row.values, filter.toList.any (·.mayFailOn ctx row) = false) :
    deleteJsonReady ctx table filter [] = true := by
  exact deleteJsonReady_of_safe safe

/-- A statement without counter reads has no unknown counter. Proof sketch: rewrite the
read list to empty. -/
theorem no_counters (s : Resolved.Statement) (c : Counters) (empty : s.counterReads = []) :
    c.firstUnknown s.counterReads = none := by rw [empty, Counters.firstUnknown_nil]

/-- A statement without clock reads gets the constant clock value zero. Proof sketch:
simplify the statement clock using the no-read flag. -/
theorem timed_without_read {s : Resolved.Statement} (h : s.readsClock = false) :
    statementClock clock index s = some 0 := by simp [statementClock, h]
/-- A clock-reading statement gets the supplied clock value at its statement index.
Proof sketch: unfold the statement clock and use the supplied clock. -/
theorem timed_with_clock {s : Resolved.Statement} (h : s.readsClock = true)
    (known : clock = some f) : statementClock clock index s = some (f index) := by
  simp [statementClock, h, known]
/-- A statement that reads only changes() has its counter when the change count is known.
Proof sketch: reduce the counter lookup to the known changes count. -/
theorem changes_known {s : Resolved.Statement} {c : Counters}
    (reads : s.counterReads = [.changes]) (known : c.changes = some n) :
    c.firstUnknown s.counterReads = none := by rw [reads, Counters.firstUnknown_changes known]

end PlainDeleteCoverage

/-! A DELETE returning the values of its written rows. -/

/-- For every connection, clock, index and parameter list, suppose resolution gives a DELETE
with RETURNING columns and no write programs. A missing clock or unknown counter ends the run.
An absent target or unsupported write ends the run as unmodeled. A successful write installs
the changed rows, applies its counters and returns the normalized projections of the written rows.
DELETE has no constraint failure.
There are no other executions. Proof sketch: take the ordinary write's guards and evaluate
the transition and the projected rows on the resulting effect. -/
@[step_rule] theorem runScriptStep_deleteReturning_eq {context : ResolveContext} {clock : Option Clock} {index : Nat}
    {connection : Connection} {statement : Syntax.Statement} {parameters : List Value} {after : ResolveState}
    {head : Resolved.Expr × String} {tail : List (Resolved.Expr × String)}
    {target : Nat} {filter : Option Resolved.Expr} {subqueries : List Resolved.Query}
    (found : resolveStatement context connection.resolveState statement =
      .ok (.delete target filter (head :: tail) subqueries none, after)) :
    runScriptStep context clock index connection statement parameters =
      match statementClock clock index (.delete target filter (head :: tail) subqueries none) with
      | none => .ended clockUnmodeled
      | some value =>
        let reads := (Resolved.Statement.delete target filter (head :: tail) subqueries none).counterReads
        match connection.state.counters.firstUnknown reads with
        | some kind => .ended (counterUnknownReason kind)
        | none =>
          let database := connection.state.database
          match database.table target with
          | none => .ended unmodeledHere
          | some table =>
            let eval := Resolved.statementContext value (connection.state.counters.view reads) parameters database subqueries
            let chosen := table.scanRows.filter (LiteralData.selected eval filter)
            let changed := chosen.length
            let written := chosen.map (·.values)
            if Resolved.subqueriesPlain subqueries && deleteJsonReady eval table filter (head :: tail) then
              .continued (Output.bag (returnedRows eval (head :: tail) written)) (connection.afterWrite
                (database.setRows target (LiteralData.deleted eval table filter).rows)
                { changes := some changed, total := changed }) []
            else .ended unmodeledHere := by
  have ordinary : (Resolved.Statement.delete target filter (head :: tail) subqueries none).isControl = false := by
    rw [Resolved.Statement.isControl_eq]
  have same := (resolveStatement_certificate context connection.resolveState after statement _ found).after
  rw [ResolveState.after_of_isControl connection.resolveState ordinary] at same
  apply runScriptStep_of_clock_counter found
  intro value known
  simp only [ranScriptStep, advanceRun_ordinary index _ connection.state _ ordinary, SqlState.statementRun,
    runStatement, known, Option.isNone_none, Bool.and_true]
  cases located : connection.state.database.table target with
  | none => simp [SqlState.publish, SqlTransition.counted, Output.ofStep, haltError_failed]
  | some table =>
    simp only [StatementRun.withKeys, Option.map_none]
    generalize evalEq : Resolved.statementContext value (connection.state.counters.view
      (Resolved.Statement.delete target filter (head :: tail) subqueries none).counterReads) parameters connection.state.database
      subqueries = eval
    by_cases ready : (Resolved.subqueriesPlain subqueries && deleteJsonReady eval table filter (head :: tail)) = true
    · simp only [ready, ite_true]
      simp [SqlState.publish, SqlTransition.counted, Output.ofStep, haltError, statementOutput,
        located, Resolved.Statement.returnsRows, StatementExecution.ofAlternatives, RunStep.withOthers,
        Connection.afterStep, Connection.afterWrite, LiteralData.changedCounts, same, Connection.resolveState, evalEq]
      rfl
    · simp only [Bool.not_eq_true] at ready
      simp [ready]

end Belay.Sqlite.Model
