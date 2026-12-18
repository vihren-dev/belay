module

public import Belay.Sqlite.Model.Execution.Claims.RunOnFoundLaws
public import Belay.Sqlite.Model.Execution.Dispatch.ResolvedStepOutput
public import Belay.Sqlite.Model.Query.Calm.StatementCalmLaws
public import Belay.Sqlite.Model.Query.Eval.CorrelatedSubqueryRunLaws
public import Belay.Sqlite.Model.Resolution.Select.OneTableLaws
import Belay.Sqlite.Model.Expressions.ExprEvalLaws
import Belay.Sqlite.Model.Expressions.ExprFaultRulesLaws
import Belay.Sqlite.Model.Query.Calm.ExprCalmLaws
import Belay.Sqlite.Model.Query.Calm.OneTableStatementOutputLaws
import Belay.Sqlite.Model.Query.Eval.FirstTableSourceLaws
import Belay.Sqlite.Model.Query.Eval.PlainScanLaws
import Belay.Sqlite.Model.Query.Eval.SelectSubqueryRulesLaws
import all Belay.Sqlite.Model.Execution.Claims.QueryStepOutputLaws
import all Belay.Sqlite.Model.Execution.Claims.RunOnFoundLaws
import all Belay.Sqlite.Model.Execution.Claims.SelectExecutionRuleLaws
import all Belay.Sqlite.Model.Execution.Dispatch.ScriptRun
import all Belay.Sqlite.Model.Execution.Dispatch.SelectCalmRuleLaws
import all Belay.Sqlite.Model.Execution.Dispatch.SelectExecutionRuleLaws
import all Belay.Sqlite.Model.Execution.Dispatch.SelectOneSubqueryContextLaws
import all Belay.Sqlite.Model.Execution.State.Clock
import all Belay.Sqlite.Model.Execution.State.Connection
import all Belay.Sqlite.Model.Execution.State.Output
import all Belay.Sqlite.Model.Execution.State.SqlState
import all Belay.Sqlite.Model.Execution.State.StatementCalmLaws
import all Belay.Sqlite.Model.Execution.State.StatementClock

public section

set_option doc.verso true

/-! The output of a statement of one table with subqueries (task 20261027): {lit}`SELECT p1, p2, … FROM t WHERE
condition` with one subquery, as {name}`Belay.Sqlite.Model.Resolved.Query.oneTable` with the width 0. The output is
the rows of {lit}`t` that the condition keeps, with the result expressions, as one bag
({name}`Belay.Sqlite.Model.Output.bag`) because SQLite does not promise an order for a query without
{lit}`ORDER BY`. Two such statements with conditions that keep the same rows give the same output. -/

namespace Belay.Sqlite.Model

/-- For every connection, values, table at a position of the database, condition, result expressions and subquery, when
the expressions of the statement are calm and have no fault over the empty row and over each row of the table in the
context of the statement and dispatch keeps the raw run, the output of the step of
{name}`Resolved.Query.oneTable` with the subquery, with any clock and
index, is the rows of the table that the condition keeps, with the values of the result expressions, as one bag
({name}`Output.bag`).
The condition and the result expressions are evaluated in the context of the statement. Proof sketch:
{name}`resolvedStepOutput_select_unordered`, ready by {name}`Connection.SelectReady.of_faultless` with the source
rows of the table ({name}`Resolved.Query.source_first`), and the result rows of
{name}`Resolved.Query.results_plain_unordered`. -/
theorem resolvedStepOutput_oneTable_rows (clock : Option Clock) (index position : Nat) (connection : Connection)
    (parameters : List Value) (table : Table) (condition : Option Resolved.Expr) (projections : List Resolved.Expr)
    (names : List String) (inner : Resolved.Query)
    (present : connection.state.database.table position = some table)
    (conditionCalm : ∀ expression ∈ condition.toList, expression.Calm)
    (projectionsCalm : ∀ expression ∈ projections, expression.Calm)
    (innerCalm : ∀ expression ∈ inner.expressions, expression.Calm)
    (faultless : ∀ row ∈ [] :: Resolved.sourceRows table, ∀ expression ∈ condition.toList ++ projections,
      (expression.evaluate (connection.queryContext parameters
        (Resolved.Query.oneTable position 0 condition projections names) [inner]) row).2 = .none)
    (dispatch : let q := Resolved.Query.oneTable position 0 condition projections names
      q.nestedAnswer [inner] (connection.queryContext parameters q [inner])
        connection.state.database none (q.runOn 0
          (connection.state.counters.view (Resolved.Statement.query q [inner]).counterReads)
          parameters connection.state.database [inner]) = none := by rfl) :
    resolvedStepOutput clock index connection parameters
        (.query (Resolved.Query.oneTable position 0 condition projections names) [inner]) =
      Output.bag (((Resolved.sourceRows table).filter (Resolved.conditionKeeps condition
        (connection.queryContext parameters (Resolved.Query.oneTable position 0 condition projections names)
          [inner]))).map fun row => projections.map fun expression =>
        expression.eval (connection.queryContext parameters
          (Resolved.Query.oneTable position 0 condition projections names) [inner]) row) := by
  have calm := Resolved.Query.oneTable_calm position condition projections names inner conditionCalm projectionsCalm
    innerCalm
  have context := Connection.queryContext_calm connection parameters _ [inner] calm
  let query := Resolved.Query.oneTable position 0 condition projections names
  have single : query.compound = none := by simp [query, Resolved.Query.oneTable_eq, Resolved.Query.simple_eq]
  have noDistinct : query.distinct = none := by simp [query, Resolved.Query.oneTable_eq, Resolved.Query.simple_eq]
  have plain : query.aggregate = false := by simp [query, Resolved.Query.oneTable_eq, Resolved.Query.simple_eq]
  have unordered : query.orderBy = [] := by simp [query, Resolved.Query.oneTable_eq, Resolved.Query.simple_eq]
  have offset : query.offset = 0 := by simp [query, Resolved.Query.oneTable_eq, Resolved.Query.simple_eq]
  have limit : query.limit = none := by simp [query, Resolved.Query.oneTable_eq, Resolved.Query.simple_eq]
  have ready := Connection.SelectReady.of_faultless connection parameters (query := query) calm single
    (Resolved.Query.bindWindow_literal _ _ (by simp [query, Resolved.Query.oneTable_eq, Resolved.Query.simple_eq])
      (by simp [query, Resolved.Query.oneTable_eq, Resolved.Query.simple_eq]))
    (Resolved.Query.source_first _ _ _ position table
      (by simp [query, Resolved.Query.oneTable_eq, Resolved.Query.simple_eq]) present)
    (by simp) (fun row member expression inside => by
      simp only [query, Resolved.Query.oneTable_expressions] at inside
      rw [← context]
      exact faultless row member expression inside)
    (Resolved.Query.overflowOutcome_nonaggregate plain _ _)
    (by simp [Resolved.Query.distinctRecordsCertain_of_none _ _ noDistinct]) dispatch
  rw [resolvedStepOutput_select_unordered clock index connection parameters
    (by simp [statementClock, query, calm.readsClock]) ready
      (Resolved.Query.permittedOn_of_plain plain noDistinct dispatch) unordered offset limit,
    Resolved.Query.results_plain_unordered _ single noDistinct plain unordered offset limit]
  have keeps (ctx : Resolved.EvalContext) : Resolved.conditionKeeps condition ctx =
      fun row => condition.all fun expr => Resolved.truthy (expr.eval ctx row) :=
    funext (Resolved.conditionKeeps_eq condition ctx)
  simp [keeps, Resolved.Query.rowOutput_eq, Resolved.filtered_eq, query, Resolved.Query.oneTable_eq,
    Resolved.Query.simple_eq, Function.comp_def, Connection.queryContext]

/-- **Same rows, same output.** The conclusion has a list of rows that both outputs equal. For every connection, values, table at a position of the database, two optional
conditions, positions of result columns, and two subqueries, when the expressions of both statements are calm and have
no fault over the empty row and over each row of the table (each in the context of its own statement), and the two
raw runs pass dispatch and both conditions keep the same rows of the table (each in its own
context), the steps of the two statements with any clock
and index both give rows, and the same rows ({name}`Output.bag` of one list). The result expressions are the cells of the table at the positions, which do not
depend on the context. Proof sketch: {name}`resolvedStepOutput_oneTable_rows` gives each output as the kept rows with
the cells; the lists of kept rows are equal by {name}`List.filter_congr`. -/
theorem resolvedStepOutput_oneTable_congr (clock : Option Clock) (index position : Nat) (connection : Connection)
    (parameters : List Value) (table : Table) (conditionFirst conditionSecond : Option Resolved.Expr)
    (columns : List Nat) (namesFirst namesSecond : List String) (innerFirst innerSecond : Resolved.Query)
    (present : connection.state.database.table position = some table)
    (calmFirst : ∀ expression ∈ conditionFirst.toList, expression.Calm)
    (calmSecond : ∀ expression ∈ conditionSecond.toList, expression.Calm)
    (innerCalmFirst : ∀ expression ∈ innerFirst.expressions, expression.Calm)
    (innerCalmSecond : ∀ expression ∈ innerSecond.expressions, expression.Calm)
    (faultlessFirst : ∀ row ∈ [] :: Resolved.sourceRows table, ∀ expression ∈ conditionFirst.toList,
      (expression.evaluate (connection.queryContext parameters
        (Resolved.Query.oneTable position 0 conditionFirst (columns.map .column) namesFirst) [innerFirst]) row).2 =
        .none)
    (faultlessSecond : ∀ row ∈ [] :: Resolved.sourceRows table, ∀ expression ∈ conditionSecond.toList,
      (expression.evaluate (connection.queryContext parameters
        (Resolved.Query.oneTable position 0 conditionSecond (columns.map .column) namesSecond) [innerSecond]) row).2 =
        .none)
    (sameKept : ∀ row ∈ Resolved.sourceRows table,
      Resolved.conditionKeeps conditionFirst (connection.queryContext parameters
        (Resolved.Query.oneTable position 0 conditionFirst (columns.map .column) namesFirst) [innerFirst]) row =
      Resolved.conditionKeeps conditionSecond (connection.queryContext parameters
        (Resolved.Query.oneTable position 0 conditionSecond (columns.map .column) namesSecond)
          [innerSecond]) row)
    (dispatchFirst : 
      let q := Resolved.Query.oneTable position 0 conditionFirst
        (columns.map Resolved.Expr.column) namesFirst
      q.nestedAnswer [innerFirst] (connection.queryContext parameters q [innerFirst])
        connection.state.database none (q.runOn 0
          (connection.state.counters.view (Resolved.Statement.query q [innerFirst]).counterReads)
          parameters connection.state.database [innerFirst]) = none := by rfl)
    (dispatchSecond : 
      let q := Resolved.Query.oneTable position 0 conditionSecond
        (columns.map Resolved.Expr.column) namesSecond
      q.nestedAnswer [innerSecond] (connection.queryContext parameters q [innerSecond])
        connection.state.database none (q.runOn 0
          (connection.state.counters.view (Resolved.Statement.query q [innerSecond]).counterReads)
          parameters connection.state.database [innerSecond]) = none := by rfl) :
    ∃ rows : List (List Value), resolvedStepOutput clock index connection parameters
        (.query (Resolved.Query.oneTable position 0 conditionFirst (columns.map .column) namesFirst) [innerFirst]) =
          Output.bag rows ∧
      resolvedStepOutput clock index connection parameters
        (.query (Resolved.Query.oneTable position 0 conditionSecond (columns.map .column) namesSecond)
          [innerSecond]) = Output.bag rows := by
  have columnsCalm : ∀ expression ∈ columns.map Resolved.Expr.column, expression.Calm := by
    intro expression member
    obtain ⟨column, _, rfl⟩ := List.mem_map.mp member
    exact Resolved.Expr.calm_column _
  rw [resolvedStepOutput_oneTable_rows clock index position connection parameters table conditionFirst
      (columns.map .column) namesFirst innerFirst present calmFirst columnsCalm innerCalmFirst
        ?_ dispatchFirst,
    resolvedStepOutput_oneTable_rows clock index position connection parameters table conditionSecond
      (columns.map .column) namesSecond innerSecond present calmSecond columnsCalm
        innerCalmSecond ?_ dispatchSecond]
  · refine ⟨_, rfl, Eq.symm ?_⟩
    congr 2
    · funext row
      simp [Resolved.Expr.eval_column]
    · exact List.filter_congr sameKept
  · intro row member expression inside
    rcases List.mem_append.mp inside with inside | inside
    · exact faultlessSecond row member expression inside
    · obtain ⟨column, _, rfl⟩ := List.mem_map.mp inside
      exact Resolved.Expr.fault_column _ _ _
  · intro row member expression inside
    rcases List.mem_append.mp inside with inside | inside
    · exact faultlessFirst row member expression inside
    · obtain ⟨column, _, rfl⟩ := List.mem_map.mp inside
      exact Resolved.Expr.fault_column _ _ _

end Belay.Sqlite.Model
