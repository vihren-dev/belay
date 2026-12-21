import Belay.Sqlite.Model.Query.Eval.ExceptRunLaws
import Belay.Sqlite.Model.Query.Steps.PermittedOutputLaws
import Belay.Sqlite.Model.Query.Eval.ExceptSubqueryRunLaws
import Belay.Sqlite.Model.Query.Eval.TwoStateNotExistsExceptLaws
import Belay.Sqlite.Model.Expressions.RowwiseExprLaws
import Belay.Sqlite.Model.Query.Steps.NestedAgreementLaws
import Belay.Sqlite.Model.Expressions.BoundContextLaws
import Belay.Sqlite.Model.Query.Calm.StatementCalmLaws
import Belay.Sqlite.Model.Query.Eval.SelectSubqueryRulesLaws
import Belay.Sqlite.Model.Query.Calm.QueryPlainLaws
import Belay.Sqlite.Model.Query.Eval.PlainQueryRulesLaws
import Belay.Sqlite.Model.Query.Calm.QueryReadinessLaws
import Belay.Sqlite.Model.Query.Eval.QueryLaws
import Belay.Sqlite.Model.Query.Eval.QueryWindowLaws
import Belay.Sqlite.Model.Query.Eval.TwoStateContextLaws
import Belay.Sqlite.Model.Query.Calm.TwoStateNotExistsExceptOutputLaws
import Belay.Sqlite.Model.Tooling.Counterexamples.TwoStateQuerySteps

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
  have value : ((Resolved.Expr.not (.exists 0)).evaluate
      (connection.queryContextFrom parameters (Resolved.Query.selectOneWhere (.not (.exists 0)))
        (Resolved.notExistsExceptSubqueries compound position condition columns names) initial) []) =
      (.integer 1, .none) := by
    simp [Resolved.Expr.evaluate, Connection.queryContextFrom, empty, quiet, truth, Value.not, Value.isNull, Resolved.truthy]
  have faultless : ∀ row ∈ [] :: [[]], ∀ expression ∈ (Resolved.Query.selectOneWhere (.not (.exists 0))).expressions,
      (expression.evaluate (connection.queryContextFrom parameters (Resolved.Query.selectOneWhere (.not (.exists 0)))
        (Resolved.notExistsExceptSubqueries compound position condition columns names) initial) row).2 = .none := by
    intro row member expression inside
    have : row = [] := by simpa using member
    subst this
    exact Resolved.Query.selectOneWhere_faultless _ _ (by rw [value]) expression inside
  have ran := Resolved.Query.run_of_faultless _ rfl rfl rfl calm.query_plain faultless rfl
  let q := Resolved.Query.selectOneWhere (.not (.exists 0))
  let subs := Resolved.notExistsExceptSubqueries compound position condition columns names
  have plain : Resolved.subqueriesPlain (q.nestedSubqueries subs) = true := calm.subqueries_plain
  have localRead {e : Resolved.Expr} (h : e.Rowwise) : e.any Resolved.Expr.namesSubquery =
    false := by
    induction h <;> simp_all [Resolved.Expr.any, Resolved.Expr.namesSubquery]
  have clean {t : Resolved.Query} (rowwise : ∀ e ∈ t.expressions, e.Rowwise) :
      t.withoutExpressionSubqueries = true := by
    simp only [Resolved.Query.withoutExpressionSubqueries, Bool.not_eq_true', List.any_eq_false]
    exact fun e he => by simp [localRead (rowwise e he)]
  have left := Resolved.Query.simple_expressions_rowwise
    [{kind := .inner, source := .initialTable position, condition := none}] (some condition)
    columns names (by simp [Resolved.QuerySource.expressions]) (by simpa using conditionOk)
      columnsOk
  have right := Resolved.Query.simple_expressions_rowwise [Resolved.QuerySource.first position]
    none columns names (by simp [Resolved.QuerySource.first, Resolved.QuerySource.expressions])
    (by simp) columnsOk
  have stable : q.plainScans subs = true := by
    unfold Resolved.Query.plainScans
    rw [plain]
    have main : q.plainScan = true := rfl
    suffices q.existenceInputs subs = true by simp [main, this]
    have pureLeft := clean left
    have pureRight := clean right
    have ce : compound.withoutExpressionSubqueries = true := by
      simp [Resolved.Query.withoutExpressionSubqueries, shape.expressions]
    have scanLeft : (Resolved.initialTerm position condition columns names).plainScan = true := rfl
    have scanRight : (Resolved.currentTerm position columns names).plainScan = true := rfl
    unfold Resolved.Query.existenceInputs
    rw [show q.anyReader (fun _ r => r != .existence) = false by rfl]
    simp only [subs, Resolved.notExistsExceptSubqueries, List.all_cons, List.all_nil,
      pureLeft, pureRight, ce, shape.compound, shape.orderBy, shape.limit, shape.limitParameter,
      shape.offset, shape.offsetParameter, Resolved.Query.childIndices]
    simp [Resolved.Query.simple,
      Resolved.QuerySource.first] at pureLeft pureRight scanLeft scanRight
    simp [Resolved.Query.simple, Resolved.QuerySource.first, scanLeft,
      scanRight]
  have branch (ran) := q.nestedAnswer_of_plainScans
    (connection.queryContextFrom parameters q subs initial) connection.state.database
    (some initial) ran rfl stable (by simp [Resolved.Query.usesBlock, plain,
      show q.childIndices = [] by rfl, show q.distinct = none by rfl])
  refine resolvedStepOutput_query_hasRows_of_clean_from index connection parameters _ _ _ initial
    { rows := [[]], width := 0, fault := .none } _ calm (branch _)
      (Resolved.Query.source_noFrom_from _ _ _ _ rfl)
    (Resolved.Query.bindWindow_literal _ _ rfl rfl) ran rfl rfl rfl
    (by
      rw [← ran]
      simp [Resolved.Query.readinessWith, ran,
        Resolved.Query.overflowOn_of_not_aggregate (query := Resolved.Query.selectOneWhere _) rfl
          rfl])
    rfl (Resolved.Query.permittedOn_of_plain rfl rfl (branch _)) ?_
  rw [Ne, Resolved.Query.results_eq_nil_iff_plain _ rfl rfl rfl rfl (by simp [Resolved.Query.simple])]
  intro empty
  have kept := (Resolved.mem_filtered _ (Resolved.Query.selectOneWhere (.not (.exists 0))) [[]] []).mpr
    ⟨by simp, by
      change Resolved.truthy (((Resolved.Expr.not (.exists 0)).evaluate
        (connection.queryContextFrom parameters (Resolved.Query.selectOneWhere (.not (.exists 0)))
          (Resolved.notExistsExceptSubqueries compound position condition columns names) initial) []).1) = true
      rw [value]
      rfl⟩
  rw [empty] at kept
  simp at kept

end Belay.Sqlite.Model
