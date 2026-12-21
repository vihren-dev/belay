module

public import Belay.Sqlite.Model.Execution.Claims.QueryOutputLaws
public import Belay.Sqlite.Model.Execution.Claims.QueryOutputStepLaws
public import Belay.Sqlite.Model.Execution.Dispatch.ScriptRun
public import Belay.Sqlite.Model.Execution.State.Output
public import Belay.Sqlite.Model.Expressions.ContextLaws
public import Belay.Sqlite.Model.Query.Calm.StatementCalmLaws
public import Belay.Sqlite.Model.Query.Eval.StatementSubqueryLaws
public import Belay.Sqlite.Model.Query.Exec
public import Belay.Sqlite.Model.Resolution.Select.CorrelatedQueryLaws
import Belay.Sqlite.Model.Expressions.EvaluationLaws
import Belay.Sqlite.Model.Forms.FormLaws
import Belay.Sqlite.Model.Query.Calm.SelectResolutionLaws
import Belay.Sqlite.Model.Query.Eval.QueryRulesLaws
import Belay.Sqlite.Model.Query.Eval.ScanLaws
import Belay.Sqlite.Model.Query.Eval.SelectSubqueryRulesLaws
import Belay.Sqlite.Model.Query.Eval.SourceLaws
import all Belay.Sqlite.Model.Execution.Claims.QueryOutputCasesLaws
import all Belay.Sqlite.Model.Execution.Claims.QueryOutputFactsLaws
import all Belay.Sqlite.Model.Execution.Claims.QueryOutputLaws
import all Belay.Sqlite.Model.Execution.Claims.QueryOutputStepLaws
import all Belay.Sqlite.Model.Execution.Claims.SelectExecutionLaws
import all Belay.Sqlite.Model.Execution.Dispatch.ScriptRun
import all Belay.Sqlite.Model.Execution.Dispatch.SelectExecutionRuleLaws
import all Belay.Sqlite.Model.Execution.Dispatch.SelectReadinessLaws
import all Belay.Sqlite.Model.Execution.State.Connection
import all Belay.Sqlite.Model.Execution.State.Output
import all Belay.Sqlite.Model.Execution.State.SqlState
import all Belay.Sqlite.Model.Execution.State.StatementExecutionLaws

public section

set_option doc.verso true

/-! The failure rule of a SELECT (ADR 0027, D5): a query statement that the model describes and
whose run certainly fails ({lit}`Query.mustFail`) outputs the error of a failing function. It is
the error counterpart of the execution rule: the readiness premises stay, but the run has the
fault {lit}`Fault.must` in place of no fault. A call such as {lit}`abs(-9223372036854775808)`,
whose argument is known, fails in this way. -/

namespace Belay.Sqlite.Model

/-- Failure rule: for every clock, index, connection, values and query statement that is no
compound and that the step runs at a clock value ({name}`statementClock`), with known counters,
source rows {lit}`source` and a window that binds to the query {lit}`bound`: when no nested
subquery has a fallible call ({name}`Resolved.subqueriesPlain`), the source does not possibly fail,
no aggregate of {lit}`bound` over the source rows overflows in any arrangement of the rows
({name}`Resolved.Query.overflowOutcome` gives {lean}`some false`), and {lit}`bound`
certainly fails ({name}`Resolved.Query.mustFail`), and each linked reader keeps the raw answer,
the output of the step
({name}`resolvedStepOutput`) is the error of a failing function. Whether {lit}`bound` also possibly
fails does not matter. Proof sketch: {name}`Resolved.Query.run_single` gives the fault
{lean}`Resolved.Fault.must` and no overflow ({name}`Resolved.Query.fails_of_overflowOutcome`), so
the readiness check gives the error and the model describes the statement, and
{name}`Resolved.Query.outputOn_function` gives the error. -/
theorem resolvedStepOutput_select_mustFail (clock : Option Clock) (index : Nat) (connection : Connection)
    (parameters : List Value) {query : Resolved.Query} {subqueries : List Resolved.Query} {value : Int}
    {source : Resolved.SourceRows} {bound : Resolved.Query}
    (single : query.compound = none)
    (clocked : statementClock clock index (.query query subqueries) = some value)
    (known : connection.state.counters.firstUnknown (Resolved.Statement.query query subqueries).counterReads = none)
    (found : query.source (connection.queryContextAt value parameters query subqueries) connection.state.database =
      some source)
    (plain : Resolved.subqueriesPlain (query.nestedSubqueries subqueries) = true)
    (sourceCertain : source.fault ≠ .may)
    (window : query.bindWindow parameters = some bound)
    (noOverflow : bound.overflowOutcome (connection.queryContextAt value parameters query
      subqueries)
      source.rows = some false)
    (mustFail : bound.mustFail (connection.queryContextAt value parameters query subqueries)
      source.rows = true)
    (reader : ∀ p, query.readerRoot? subqueries
        (connection.queryContextAt value parameters query subqueries) = some p →
      p.answer (connection.queryContextAt value parameters query subqueries)
        connection.state.database none (query.runOn value
          (connection.state.counters.view
            (Resolved.Statement.query query subqueries).counterReads)
          parameters connection.state.database subqueries) = none := by
      intro p h
      contradiction) :
    resolvedStepOutput clock index connection parameters (.query query subqueries) =
      .error ExecutionError.functionError.primaryCode := by
  have noSources : bound.sources = [] := by
    exact Resolved.Query.sources_nil_of_mustFail mustFail
  obtain ⟨_, _, shape⟩ := Resolved.Query.bindWindow_some parameters query bound window
  have empty : query.sources = [] := by simpa [shape] using noSources
  have run := Resolved.Query.run_single (connection.queryContextAt value parameters query subqueries) query source.rows
    single (by simpa using window)
  have overflow : bound.fails (connection.queryContextAt value parameters query subqueries)
    source.rows = false :=
    Resolved.Query.fails_of_overflowOutcome noOverflow
      (Resolved.BlockCertificate.arrangesGroups_of_valid
        (Resolved.BlockCertificate.valid_default
          (connection.queryContextAt value parameters query subqueries) bound source.rows))
  have sourceNone : source.fault = .none := by
    cases fault : source.fault
    · rfl
    · exact absurd fault sourceCertain
    · exact absurd fault (Resolved.Query.source_fault_ne_must found)
  have overflowOn : query.overflowOn (connection.queryContextAt value parameters query subqueries)
      source.rows = some false := by
    rw [Resolved.Query.overflowOn_of_bound (bound := bound) _ single (by simpa using window)]
    exact noOverflow
  have branch : query.nestedAnswer subqueries (connection.queryContextAt value parameters query
      subqueries) connection.state.database none (query.runOn value
        (connection.state.counters.view (Resolved.Statement.query query subqueries).counterReads)
        parameters connection.state.database subqueries) = none := by
    exact Resolved.Query.nestedAnswer_sourceFree empty single plain reader
  rw [resolvedStepOutput_query_at clock index connection parameters query subqueries clocked known]
  have described : query.described value
      (connection.state.counters.view (Resolved.Statement.query query subqueries).counterReads) parameters
      connection.state.database subqueries = true := by
    simp only [Resolved.Query.described_eq, branch, Resolved.Query.readyWith_eq]
    simp only [Resolved.Query.runOn_eq]
    rw [found]
    simp [plain, Resolved.Query.readinessWith_eq, sourceNone, run, mustFail, overflowOn,
      Resolved.Query.refusesDistinct_eq]
  simp only [described, ite_true]
  exact Resolved.Query.outputOn_function query value _ parameters connection.state.database
    subqueries source branch found
    (by rw [run]) (by rw [run]; exact overflow) (by rw [run]; simp [mustFail])

/-! The output of a statement of one table with subqueries (task 20261027): {lit}`SELECT p1, p2, … FROM t WHERE
condition` with one subquery, as {name}`Belay.Sqlite.Model.Resolved.Query.oneTable` with the width 0. The output is
the rows of {lit}`t` that the condition keeps, with the result expressions, as one bag
({name}`Belay.Sqlite.Model.Output.bag`) because SQLite does not promise an order for a query without
{lit}`ORDER BY`. Two such statements with conditions that keep the same rows give the same output. -/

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

/-! The output of a calm query over the rows scanned from one table. -/

variable {permits : Bags.Ranked (List Value) → Prop}

/-- At any clock, index and connection with a table at the given position, the output of a calm
one-table query returns a ranked result with a property ({name}`Output.returnsResult`) exactly when
every result that the model permits for its scan has that property. The source is the first table, the query is simple, the window binds without
parameters, the scan rules out overflow in any arrangement of the rows
({name}`Resolved.Query.overflowOutcome`), and the statement has no permitted output
({name}`Resolved.Query.permittedOn`). An uncertain DISTINCT needs no premise: the meaning covers
the statement, and the premise on the permitted output rules such a DISTINCT out. Proof sketch:
{name}`Connection.SelectReady.of_faultless` supplies readiness and {name}`resolvedStepOutput_select`
evaluates the output in the context of the bound parameter values. -/
theorem resolvedStepOutput_calm_scan (clock : Option Clock) (index : Nat) (connection : Connection)
    (parameters : List Value) {query : Resolved.Query} {position : Nat} {table : Table}
    (sources : query.sources = [.first position]) (present : connection.state.database.table position = some table)
    (calm : (Resolved.Statement.query query []).Calm) (single : query.compound = none)
    (limitParameter : query.limitParameter = none) (offsetParameter : query.offsetParameter = none)
    (noOverflow : query.overflowOutcome (Resolved.EvalContext.bound parameters) (Resolved.sourceRows
      table) =
      some false)
    (listed : query.permittedOn 0
      (connection.state.counters.view (Resolved.Statement.query query []).counterReads)
      parameters connection.state.database [] = none)
    (property : Bags.Ranked (List Value) → Prop) :
    (resolvedStepOutput clock index connection parameters (.query query [])).returnsResult
        permits property ↔
      ∀ result ∈ query.possibleResults (Resolved.EvalContext.bound parameters) (Resolved.sourceRows table),
        property result := by
  have faultless := calm.faultless_nil connection parameters (rows := Resolved.sourceRows table)
  rw [Connection.queryContext_calm _ parameters query [] calm] at faultless
  have context : Resolved.EvalContext.statement parameters connection.state.database [] =
      Resolved.EvalContext.bound parameters := by
    rw [← Connection.queryContext_calm connection parameters query [] calm,
      Connection.queryContext_of_quiet connection parameters query calm.quiet]
  have noOverflowStatement : query.overflowOutcome
      (Resolved.EvalContext.statement parameters connection.state.database []) (Resolved.sourceRows table) =
        some false := by rw [context]; exact noOverflow
  have covered : query.coveredWith [] = true := by
    simp [Resolved.Query.coveredWith_eq, sources, single, Resolved.QuerySource.first_eq,
      Resolved.Source.table_isSubquery]
  have ready := Connection.SelectReady.of_faultless connection parameters calm single
    (Resolved.Query.bindWindow_literal parameters query limitParameter offsetParameter)
    (Resolved.Query.source_first _ query connection.state.database position _ sources present) (by simp)
    faultless noOverflowStatement (by simp [covered])
    (Resolved.Query.nestedAnswer_nil query (connection.queryContext parameters query [])
      connection.state.database none _ (by
        rw [Connection.queryContext_of_quiet connection parameters query calm.quiet, Resolved.EvalContext.bound_eq]
        exact Resolved.EvalContext.plain_aggregates 0))
  rw [resolvedStepOutput_select clock index connection parameters (by simp [statementClock,
    calm.readsClock]) ready listed,
    show connection.queryContextAt 0 parameters query [] = Resolved.EvalContext.bound parameters
      from Connection.queryContext_of_quiet _ _ _ calm.quiet]
  exact query.returnsResult_possible _ _ property

end Belay.Sqlite.Model
