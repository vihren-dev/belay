module

public import Belay.Sqlite.Model.Execution.Claims.QueryOutputLaws
public import Belay.Sqlite.Model.Execution.Dispatch.ScriptRun
public import Belay.Sqlite.Model.Execution.Frame.RunStates
public import Belay.Sqlite.Model.Expressions.ContextLaws
public import Belay.Sqlite.Model.Expressions.RowwiseLaws
public import Belay.Sqlite.Model.Query.Calm.StatementCalmLaws
public import Belay.Sqlite.Model.Query.Eval.ExceptExecutionLaws
public import Belay.Sqlite.Model.Query.Eval.TwoStateLaws
public import Belay.Sqlite.Model.Query.Exec
import Belay.Sqlite.Model.Expressions.EvaluationLaws
import Belay.Sqlite.Model.Query.Calm.StatementOutputLaws
import Belay.Sqlite.Model.Query.Eval.QueryRulesLaws
import Belay.Sqlite.Model.Query.Eval.ScanLaws
import Belay.Sqlite.Model.Query.Eval.SelectSubqueryRulesLaws
import all Belay.Sqlite.Model.Execution.Claims.CounterexampleRowsLaws
import all Belay.Sqlite.Model.Execution.Claims.QueryOutputLaws
import all Belay.Sqlite.Model.Execution.Claims.QueryOutputStepLaws
import all Belay.Sqlite.Model.Execution.Dispatch.DeleteLaws
import all Belay.Sqlite.Model.Execution.Dispatch.OutputSemantics
import all Belay.Sqlite.Model.Execution.Dispatch.ScriptExecution
import all Belay.Sqlite.Model.Execution.Dispatch.ScriptRun
import all Belay.Sqlite.Model.Execution.Dispatch.SelectReadinessLaws
import all Belay.Sqlite.Model.Execution.Dispatch.StepSemantics
import all Belay.Sqlite.Model.Execution.Frame.RunStates
import all Belay.Sqlite.Model.Execution.State.Connection
import all Belay.Sqlite.Model.Execution.State.Output
import all Belay.Sqlite.Model.Execution.State.SqlState
import all Belay.Sqlite.Model.Execution.State.StatementExecutionLaws

public section

set_option doc.verso true

/-! The output of a simple query statement that reads the initial database (ADR 0017, S6). The calm
rule {name}`Belay.Sqlite.Model.resolvedStepOutput_calm_unordered` reads a statement without an initial database. Here the statement is observed with an
initial database ({name}`Belay.Sqlite.Model.resolvedStepOutput` with {lit}`some initial`): a source of the initial
origin reads it, and the subqueries of the statement read it at every depth. The output has rows when the run is
clean and the one result of the query has a row. -/

namespace Belay.Sqlite.Model

variable {permits : Bags.Ranked (List Value) → Prop}

/-- For every calm query statement observed with an initial database, whose query has source rows
and a bound window, whose run has no window mismatch, no overflow and no fault, whose readiness
check ({name}`Resolved.Query.readinessWith`) does not refuse it, whose meaning covers the statement
({name}`Resolved.Query.coveredWith`) or whose {lit}`DISTINCT` is settled
({name}`Resolved.Query.distinctSettled`), that has no permitted output
({name}`Resolved.Query.permittedOn`), and whose one result has a row, the output of its step has
rows. In plain words: when the model runs the query cleanly and the result is not empty, the
observation sees rows, whatever the other sources are. Assume block dispatch.
Proof sketch: unfold the step; the statement
reads no clock and no unknown counter, the model describes the run (the check does not refuse), the
run is no error, so the output is that of the results SQLite may give for the bound query, which has
rows exactly when its one result has ({name}`Output.hasRows_possibleResults`). -/
theorem resolvedStepOutput_query_hasRows_of_clean_from (index : Nat) (connection : Connection)
    (parameters : List Value) (query bound : Resolved.Query) (subqueries : List Resolved.Query) (initial : Database)
    (source : Resolved.SourceRows) (run : Resolved.QueryRun)
    (calm : (Resolved.Statement.query query subqueries).Calm)
    (branch : query.nestedAnswer subqueries (connection.queryContextFrom parameters query
      subqueries initial) connection.state.database (some initial) (some (source, run)) = none)
    (found : query.source (connection.queryContextFrom parameters query subqueries initial)
      connection.state.database (some initial) = some source)
    (window : query.bindWindow parameters = some bound)
    (ran : query.run (connection.queryContextFrom parameters query subqueries initial) source.rows = run)
    (mismatch : run.mismatch = false) (overflow : run.overflow = false)
    (fault : run.fault = .none)
    (ready : query.readinessWith (connection.queryContextFrom parameters query subqueries initial)
      source run ≠
      .refused)
    (settled : (query.coveredWith subqueries || query.distinctSettled
      (connection.queryContextFrom parameters query subqueries initial) source.rows) = true)
    (listed : query.permittedOn 0
      (connection.state.counters.view (Resolved.Statement.query query subqueries).counterReads)
      parameters connection.state.database subqueries (some initial) = none)
    (results : bound.results (connection.queryContextFrom parameters query subqueries initial) source.rows ≠ []) :
    (resolvedStepOutput none index connection parameters (.query query subqueries)
      (some initial)).hasRows permits = true := by
  have hrun : query.runOn 0 (connection.state.counters.view (Resolved.Statement.query query subqueries).counterReads)
      parameters connection.state.database subqueries (some initial) = some (source, run) := by
    rw [Resolved.Query.runOn_eq]
    simp only [found, Option.map_some]
    simpa [Connection.queryContextFrom] using ran
  have possible : query.possibleOn 0
      (connection.state.counters.view (Resolved.Statement.query query subqueries).counterReads) parameters
      connection.state.database subqueries (some initial) =
      some (bound.possibleResults (connection.queryContextFrom parameters query subqueries initial) source.rows) := by
    rw [Resolved.Query.possibleOn_eq, hrun]
    simp [branch, found, window, Connection.queryContextFrom]
  unfold resolvedStepOutput
  simp only [statementClock, calm.readsClock, Bool.false_eq_true, ite_false, calm.firstUnknown]
  simp only [SqlState.statementRun, runStatement, Resolved.Query.described_eq, hrun, branch,
    dispatchedEffect, Resolved.Query.readyWith_eq,
    calm.subqueries_plain, calm.firstUnknown, Option.all_some, Bool.true_and, Option.isNone_none]
  have unrefused : (query.coveredWith subqueries || !query.refusesDistinct
      (Resolved.statementContext 0
        (connection.state.counters.view (Resolved.Statement.query query subqueries).counterReads)
        parameters connection.state.database subqueries (some initial)) source.rows run) =
      true := by
    simpa [Resolved.Query.refusesDistinct_eq, fault, Connection.queryContextFrom] using settled
  simp only [show (query.readinessWith _ source run != .refused) = true by simpa using ready,
    unrefused, Bool.and_true]
  unfold Output.ofStep advanceRun advanceWith
  simp only [possibleOutput, queryEffect, mismatch, overflow, fault]
  simp [SqlState.publish, SqlTransition.counted, haltError, possible, listed]
  exact (Output.hasRows_possibleResults _ _ _).mpr results

/-! The output of {lit}`SELECT 1 WHERE NOT EXISTS (SELECT … FROM before.t WHERE p EXCEPT SELECT … FROM t)` (ADR 0017,
S6), observed with the initial database ({name}`Belay.Sqlite.Model.Resolved.notExistsExcept`). The statement has
rows when the compound is empty: every row of the first term, which reads the initial table, is a row of the second
term, which reads the current table. -/

/-- For every statement {name}`Resolved.notExistsExcept` as in {name}`Resolved.notExistsExcept_calm`, every connection,
values and initial database such that the initial table and the current table are present, every row of the first
term is a row of the second term (in the context of the values), and the rows of the first term are identical where
they compare equal: the output of the step of the statement, observed with the initial database, has rows. In plain
words: the query {lit}`SELECT 1 WHERE NOT EXISTS (… EXCEPT …)` returns its row when the compound is empty, and the
compound is empty when each row of the first term, which reads the initial table, is a row of the second term, which
reads the current table. Proof sketch: subquery 0 of the context has no row and no fault
({name}`Resolved.notExistsExcept_context_zero`), so {lit}`NOT EXISTS` is true over the one row with no cells and has no
fault, so the run of the query has no fault ({name}`Resolved.Query.run_of_faultless`), {lit}`WHERE` keeps the row
({name}`Resolved.Query.results_eq_nil_iff_plain`), the query is not an aggregate query, so the
readiness check does not refuse it and it has no permitted output, and
{name}`resolvedStepOutput_query_hasRows_of_clean_from` gives the rows. -/
theorem resolvedStepOutput_notExistsExcept_hasRows (index : Nat) (connection : Connection) (parameters : List Value)
    (initial : Database) (compound : Resolved.Query) (position : Nat) (condition : Resolved.Expr)
    (columns : List Resolved.Expr) (names : List String) (collations : List Collation)
    (initialTable currentTable : Table) (shape : compound.PlainExcept 1 2 collations) (conditionOk : condition.Rowwise)
    (columnsOk : ∀ c ∈ columns, c.Rowwise) (presentInitial : initial.table position = some initialTable)
    (presentCurrent : connection.state.database.table position = some currentTable)
    (subset : ∀ row ∈ (Resolved.initialTerm position condition columns names).results
        (Resolved.EvalContext.bound parameters) (Resolved.sourceRows initialTable),
      row ∈ (Resolved.currentTerm position columns names).results (Resolved.EvalContext.bound parameters)
        (Resolved.sourceRows currentTable))
    (identical : Resolved.equalRowsIdentical collations ((Resolved.initialTerm position condition columns names).results
      (Resolved.EvalContext.bound parameters) (Resolved.sourceRows initialTable)) = true) :
    (resolvedStepOutput none index connection parameters (Resolved.notExistsExcept compound position condition columns names)
      (some initial)).hasRows permits = true := by
  have calm := Resolved.notExistsExcept_calm compound position condition columns names collations shape conditionOk columnsOk
  obtain ⟨empty, quiet⟩ := Resolved.notExistsExcept_context_zero
    (connection.state.counters.view (Resolved.notExistsExcept compound position condition columns names).counterReads)
    parameters connection.state.database initial compound position condition columns names collations initialTable
    currentTable shape conditionOk columnsOk presentInitial presentCurrent subset identical
  let context := connection.queryContextFrom parameters (Resolved.Query.selectOneWhere (.not (.exists 0)))
    (Resolved.notExistsExceptSubqueries compound position condition columns names) initial
  have subqueryRows : (context.subqueries 0 []).rows = [] := by
    simpa [context, Connection.queryContextFrom] using empty
  have subqueryFault : (context.subqueries 0 []).fault = .none := by
    simpa [context, Connection.queryContextFrom] using quiet
  have value : ((Resolved.Expr.not (.exists 0)).evaluate context []) = (.integer 1, .none) :=
    Resolved.Expr.evaluate_not_exists_empty context [] 0 subqueryRows subqueryFault
  have faultless : ∀ row ∈ [] :: [[]], ∀ expression ∈ (Resolved.Query.selectOneWhere (.not (.exists 0))).expressions,
      (expression.evaluate (connection.queryContextFrom parameters (Resolved.Query.selectOneWhere (.not (.exists 0)))
        (Resolved.notExistsExceptSubqueries compound position condition columns names) initial) row).2 = .none := by
    intro row member expression inside
    have : row = [] := by simpa using member
    subst this
    exact Resolved.Query.selectOneWhere_faultless _ _ (by rw [value]) expression inside
  have noOverflow : (Resolved.Query.selectOneWhere (.not (.exists 0))).fails
      (connection.queryContextFrom parameters (Resolved.Query.selectOneWhere (.not (.exists 0)))
        (Resolved.notExistsExceptSubqueries compound position condition columns names) initial) [[]] = false :=
    Resolved.Query.fails_of_nonaggregate _ _ (by simp [Resolved.Query.selectOneWhere, Resolved.Query.simple_eq])
  have ran := Resolved.Query.run_of_faultless _
    (by simp [Resolved.Query.selectOneWhere, Resolved.Query.simple_eq])
    (by simp [Resolved.Query.selectOneWhere, Resolved.Query.simple_eq])
    (by simp [Resolved.Query.selectOneWhere, Resolved.Query.simple_eq]) calm.query_plain faultless noOverflow
  let q := Resolved.Query.selectOneWhere (.not (.exists 0))
  let subs := Resolved.notExistsExceptSubqueries compound position condition columns names
  have scans := Resolved.notExistsExcept_scans compound position condition columns names collations shape conditionOk columnsOk
  have branch (ran) := q.nestedAnswer_of_plainScans
    (connection.queryContextFrom parameters q subs initial) connection.state.database
    (some initial) ran (Resolved.statementContext_aggregates _ _ _ _ _ _) scans.1 scans.2
  have single : q.compound = none := by simp [q, Resolved.Query.simple_eq]
  have noDistinct : q.distinct = none := by simp [q, Resolved.Query.simple_eq]
  have plain : q.aggregate = false := by simp [q, Resolved.Query.simple_eq]
  have window (params : List Value) : q.bindWindow params = some q :=
    Resolved.Query.bindWindow_literal _ _ (by simp [q, Resolved.Query.simple_eq])
      (by simp [q, Resolved.Query.simple_eq])
  refine resolvedStepOutput_query_hasRows_of_clean_from index connection parameters q q subs initial
    { rows := [[]], width := 0, fault := .none } _ calm (branch _)
      (Resolved.Query.source_noFrom_from _ _ _ _ (by simp [q, Resolved.Query.simple_eq]))
    (window _) ran rfl rfl rfl
    (by simp [Resolved.Query.readinessWith_eq, Resolved.Query.overflowOn_of_not_aggregate single plain])
    (by simp [Resolved.Query.distinctSettled_single _ single (window _),
      Resolved.Query.distinctRecordsCertain_of_none _ _ noDistinct])
    (Resolved.Query.permittedOn_of_plain plain noDistinct (branch _)) ?_
  rw [Ne, Resolved.Query.results_eq_nil_iff_plain _ single noDistinct plain
    (by simp [q, Resolved.Query.simple_eq])
    (by simp [q, Resolved.Query.simple_eq])]
  intro emptyRows
  have kept := (Resolved.mem_filtered context q [[]] []).mpr
    ⟨by simp, by
      have filter : q.filter = some (.not (.exists 0)) := by
        simp [q, Resolved.Query.simple_eq]
      simp only [filter, Option.all_some, ← Resolved.Expr.evaluate_fst, value]
      exact Resolved.truthy_one⟩
  rw [emptyRows] at kept
  simp at kept

end Belay.Sqlite.Model
