module

import Belay.Sqlite.Model.Expressions.ExprContextLaws
import Belay.Sqlite.Model.Expressions.ExprFaultLaws
import all Belay.Sqlite.Model.Query.Calm.QueryPlainLaws
import all Belay.Sqlite.Model.Query.Eval.BlockCertificate
import all Belay.Sqlite.Model.Query.Eval.QueryFunctions
import all Belay.Sqlite.Model.Query.Eval.QueryResults
import all Belay.Sqlite.Model.Query.Eval.QueryRun
import all Belay.Sqlite.Model.Query.Eval.QueryWindow
import all Belay.Sqlite.Model.Query.Eval.QueryWindowLaws
import all Belay.Sqlite.Model.Query.Eval.SelectProjectionRulesLaws
import all Belay.Sqlite.Model.Query.Eval.SettledRun
import all Belay.Sqlite.Model.Query.Eval.SettledRunLaws
import all Belay.Sqlite.Model.Query.Eval.StatementContextLaws
import all Belay.Sqlite.Model.Query.Eval.Subqueries
import all Belay.Sqlite.Model.Query.Eval.SubqueryContext
import all Belay.Sqlite.Model.Query.Steps.ExpressionTotalReadsLaws
public import Belay.Sqlite.Model.Expressions.BoundContextLaws
public import Belay.Sqlite.Model.Expressions.EvalContextLaws
public import Belay.Sqlite.Model.Query.Eval.BlockCertificate
public import Belay.Sqlite.Model.Query.Eval.QueryFunctions
public import Belay.Sqlite.Model.Query.Eval.QueryResults
public import Belay.Sqlite.Model.Query.Eval.QueryRun
public import Belay.Sqlite.Model.Query.Eval.QueryWindow
public import Belay.Sqlite.Model.Query.Eval.StatementContextLaws
public import Belay.Sqlite.Model.Query.Eval.Subqueries
public import Belay.Sqlite.Model.Query.Eval.SubqueryContext

public section

set_option doc.verso true

/-! Subquery rules of a SELECT (ADR 0027, D1, phase {lit}`subquery`): the run of each subquery of
a calm statement, for each outer row, in the statement context; the run of a subquery that is no
compound and runs without fault; and the emptiness of its rows, which {lit}`EXISTS` reads. A
correlated subquery runs once for each outer row, so each rule takes the outer row as an
argument: a proof for one outer row does not serve another. -/

namespace Belay.Sqlite.Model

namespace Resolved

/-- Statement subquery rule: for every values, database, subqueries, index of a subquery
{lit}`inner` in the list and outer row, the run of subquery {lit}`index` in the statement context
({name}`EvalContext.statement`) is the run of {lit}`inner` for the outer row
({name}`Query.subqueryRun`) in the subquery context one depth below the length of the list
({name}`subqueryContext`). Proof sketch: the list is not empty, so the depth of the statement
context is a successor, and {name}`subqueryContext` at a successor runs the subquery at its index. -/
theorem EvalContext.statement_subqueries (parameters : List Value) (database : Database) {subqueries : List Query}
    {index : Nat} {inner : Query} (found : subqueries[index]? = some inner) (outer : List Value) :
    (EvalContext.statement parameters database subqueries).subqueries index outer =
      inner.subqueryRun (subqueryContext 0 {} parameters database subqueries none (subqueries.length - 1)) database
        outer := by
  have inside := (List.getElem?_eq_some_iff.mp found).1
  obtain ⟨depth, length⟩ : ∃ depth, subqueries.length = depth + 1 := ⟨subqueries.length - 1, by omega⟩
  simp only [EvalContext.statement, statementContext, length, subqueryContext, found, Nat.add_sub_cancel]

/-- One-subquery rule: for every values, database, subquery {lit}`inner` and outer row, the run of
subquery 0 in the statement context of the one subquery is the run of {lit}`inner` for the outer row
in the context of the values ({name}`EvalContext.bound`). Proof sketch: the statement context has
depth one, and depth 0 is the context of the values. -/
theorem EvalContext.statement_one (parameters : List Value) (database : Database) (inner : Query)
    (outer : List Value) :
    (EvalContext.statement parameters database [inner]).subqueries 0 outer =
      inner.subqueryRun (EvalContext.bound parameters) database outer := by
  simp [EvalContext.statement, statementContext, subqueryContext, EvalContext.bound_eq, EvalContext.plain_eq]

/-- One-subquery context rule: for every values, database, subquery {lit}`inner` and expression, the
expression has the same value and fault over the row with no cells in the statement context of the
one subquery as in the context of the values with the run of {lit}`inner` for that row
({name}`EvalContext.withRuns`). Proof sketch: the two contexts differ only in their subqueries,
which agree at the row with no cells ({name}`EvalContext.statement_one`), so
{name}`Expr.evaluate_withSubqueries` applies. -/
theorem Expr.evaluate_statement_one (parameters : List Value) (database : Database) (inner : Query)
    (expression : Expr) :
    expression.evaluate (EvalContext.statement parameters database [inner]) [] =
      expression.evaluate ((EvalContext.bound parameters).withRuns
        [inner.subqueryRun (EvalContext.bound parameters) database []]) [] := by
  rw [EvalContext.withRuns_eq]
  refine ((Expr.evaluate_withSubqueries (EvalContext.statement parameters database [inner]) []
    (fun index _ => ([inner.subqueryRun (EvalContext.bound parameters) database []][index]?).getD
      { rows := [], fault := .none }) (fun index => ?_) expression).1).symm.trans ?_
  · cases index with
    | zero => exact EvalContext.statement_one parameters database inner []
    | succ later => simp [EvalContext.statement, statementContext, subqueryContext]
  · simp [EvalContext.statement, statementContext, subqueryContext, EvalContext.bound_eq, EvalContext.plain_eq]

/-- For each noncompound query, context, database, outer row and optional initial database,
suppose {name}`Query.sourceAfter` finds faultless source rows and the window binds to
{lit}`bound`. Suppose {name}`Query.fails`, {name}`Query.mustFail` and {name}`Query.mayFail`
are false there, and {name}`Query.distinctRowsCertain` holds. Then {name}`Query.subqueryRun`:

* gives the result rows of {lit}`bound` and ends done without a fault,
* marks the first row and the complete rows certain when their respective windows are certain
  and either the limit is zero or {name}`Query.distinctRecordsCertain` holds, and
* uses the same condition for the first-column rows with their own window, except that a
  window with no limit and zero offset needs only window certainty.

Proof sketch: binding preserves the query shape. Apply {name}`Query.settledRun_single` with
the row test and simplify the source and run faults. -/
theorem Query.subqueryRun_clean (context : EvalContext) (database : Database)
    (outer : List Value) (initial : Option Database) {query bound : Query} {source : SourceRows}
    (single : query.compound = none)
    (found : query.sourceAfter context outer database initial = some source)
    (clean : source.fault = .none)
    (window : query.bindWindow context.parameters = some bound)
    (noOverflow : bound.fails context source.rows = false)
    (noMustFail : bound.mustFail context source.rows = false)
    (noMayFail : bound.mayFail context source.rows = false)
    (distinct : bound.distinctRowsCertain context source.rows = true) :
    let kept := bound.limit == some 0 || bound.distinctRecordsCertain context source.rows
    query.subqueryRun context database outer initial =
      { rows := bound.results context source.rows, fault := .none,
        firstCertain := bound.windowCertain context source.rows
          (some (min 1 (bound.limit.getD 1))) && kept,
        rowsCertain := bound.windowCertain context source.rows bound.limit &&
          (kept || bound.limit.isNone && bound.offset == 0),
        sourceCertain := bound.windowCertain context source.rows bound.limit true && kept,
        ending := .done } := by
  obtain ⟨limit, offset, shape⟩ := Query.bindWindow_some _ query bound window
  have boundSingle : bound.compound = none := by rw [shape]; exact single
  have boundWindow : bound.bindWindow context.parameters = some bound :=
    Query.bindWindow_literal _ bound (by rw [shape]) (by rw [shape])
  unfold Query.subqueryRun
  rw [found]
  simp only [window, Query.settledRun_single context bound source.rows (single := boundSingle)
      (window := boundWindow) (readsOrder := false), noOverflow, noMustFail,
    noMayFail, distinct, clean]
  simp [Fault.none_join, Fault.soften_none]

/-- Apply {name}`Query.subqueryRun_clean` to a noncompound query without a window
parameter and without a fallible call, whose expressions have no fault over the empty row and
over each source row: for every context, database, outer row and optional initial database, under
a faultless source, no overflow and {name}`Query.distinctRowsCertain`, the run of the query as a
subquery for the outer row has the result rows of the query over the source rows, no fault, and
ends done, with the certainty flags of {name}`Query.subqueryRun_clean` for the query itself.
The first row and derived source require record certainty or a zero limit. The first-column
window also admits an unlimited window with zero offset. Each flag requires its window test.
Proof sketch: the window binds to the query ({name}`Query.bindWindow_literal`), and expressions
without a fault give no failure ({name}`Query.mustFail_of_faultless`,
{name}`Query.mayFail_of_faultless`). -/
theorem Query.subqueryRun_of_faultless (context : EvalContext) (database : Database)
    (outer : List Value) (initial : Option Database) {query : Query} {source : SourceRows}
    (single : query.compound = none)
    (limitParameter : query.limitParameter = none) (offsetParameter : query.offsetParameter = none)
    (found : query.sourceAfter context outer database initial = some source)
    (clean : source.fault = .none)
    (plain : query.expressions.all (!·.any Expr.isFallibleCall) = true)
    (faultless : ∀ row ∈ [] :: source.rows, ∀ expression ∈ query.expressions,
      (expression.evaluate context row).2 = .none)
    (noOverflow : query.fails context source.rows = false)
    (distinct : query.distinctRowsCertain context source.rows = true) :
    let kept := query.limit == some 0 || query.distinctRecordsCertain context source.rows
    query.subqueryRun context database outer initial =
      { rows := query.results context source.rows, fault := .none,
        firstCertain := query.windowCertain context source.rows
          (some (min 1 (query.limit.getD 1))) && kept,
        rowsCertain := query.windowCertain context source.rows query.limit &&
          (kept || query.limit.isNone && query.offset == 0),
        sourceCertain := query.windowCertain context source.rows query.limit true && kept,
        ending := .done } :=
  Query.subqueryRun_clean context database outer initial single found clean
    (Query.bindWindow_literal context.parameters query limitParameter offsetParameter) noOverflow
    (Query.mustFail_of_faultless context query source.rows faultless)
    (Query.mayFail_of_faultless context query source.rows plain faultless) distinct

end Resolved

end Belay.Sqlite.Model
