module

public import Belay.Sqlite.Model.Execution.Claims.QueryOutputsLaws
public import Belay.Sqlite.Model.Execution.Dispatch.ResolvedStepOutput
public import Belay.Sqlite.Model.Expressions.BoundContextLaws
public import Belay.Sqlite.Model.Expressions.RowwiseExprLaws
public import Belay.Sqlite.Model.Query.Eval.ExceptSubqueryRunLaws
public import Belay.Sqlite.Model.Query.Eval.TwoStateNotExistsExceptLaws
import Belay.Sqlite.Model.Expressions.ExprEvalLaws
import Belay.Sqlite.Model.Query.Calm.TwoStateNotExistsExceptOutputLaws
import Belay.Sqlite.Model.Query.Eval.ExceptRunLaws
import Belay.Sqlite.Model.Query.Eval.PlainScanLaws
import Belay.Sqlite.Model.Query.Eval.QueryLaws
import Belay.Sqlite.Model.Query.Eval.SelectSubqueryRulesLaws
import Belay.Sqlite.Model.Query.Eval.TwoStateContextLaws
import all Belay.Sqlite.Model.Execution.Claims.QueryOutputsLaws
import all Belay.Sqlite.Model.Execution.Claims.QueryStepOutputLaws
import all Belay.Sqlite.Model.Execution.Claims.TwoStateQueryStepsLaws
import all Belay.Sqlite.Model.Execution.Dispatch.PlainDeleteCoverageLaws
import all Belay.Sqlite.Model.Execution.Frame.TwoStateQuerySteps
import all Belay.Sqlite.Model.Execution.State.Clock
import all Belay.Sqlite.Model.Execution.State.Connection
import all Belay.Sqlite.Model.Execution.State.SqlState

public section

set_option doc.verso true

/-! The output of {lit}`SELECT 1 WHERE NOT EXISTS (SELECT … FROM before.t WHERE p EXCEPT SELECT … FROM t)` (ADR 0017,
S6), observed with the initial database ({name}`Belay.Sqlite.Model.Resolved.notExistsExcept`). The statement has
rows when the compound is empty: every row of the first term, which reads the initial table, is a row of the second
term, which reads the current table. -/

namespace Belay.Sqlite.Model

variable {permits : Bags.Ranked (List Value) → Prop}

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
