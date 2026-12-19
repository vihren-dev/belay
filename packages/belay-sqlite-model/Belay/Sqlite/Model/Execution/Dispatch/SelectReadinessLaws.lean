module

public import Belay.Sqlite.Model.Execution.Claims.QueryOutputStepLaws
public import Belay.Sqlite.Model.Execution.Dispatch.ScriptRun
public import Belay.Sqlite.Model.Execution.Dispatch.SelectExecutionRuleLaws
public import Belay.Sqlite.Model.Expressions.ContextLaws
public import Belay.Sqlite.Model.Query.Calm.StatementCalmLaws
public import Belay.Sqlite.Model.Query.Eval.StatementContextLaws
public import Belay.Sqlite.Model.Query.Exec
import Belay.Sqlite.Model.Expressions.EvaluationLaws -- shake: keep (Verso reference to plain_quiet)
import Belay.Sqlite.Model.Expressions.StructureLaws
import Belay.Sqlite.Model.Query.Calm.QueryPlainLaws
import Belay.Sqlite.Model.Query.Calm.QueryReadinessLaws
import Belay.Sqlite.Model.Query.Eval.PossibleResultsLaws
import Belay.Sqlite.Model.Query.Eval.QueryRulesLaws
import Belay.Sqlite.Model.Query.Eval.SelectRulesLaws
import Belay.Sqlite.Model.Query.Eval.SourceLaws
import Belay.Sqlite.Model.Query.Eval.StatementSubqueryLaws
import Belay.Sqlite.Model.Query.Steps.ListingAgreementLaws
import Belay.Sqlite.Model.Resolution.Select.QueryAssemblyLaws
import all Belay.Sqlite.Model.Execution.Claims.QueryOutputFactsLaws
import all Belay.Sqlite.Model.Execution.Claims.QueryOutputStepLaws
import all Belay.Sqlite.Model.Execution.Claims.SelectExecutionLaws
import all Belay.Sqlite.Model.Execution.Dispatch.ScriptRun
import all Belay.Sqlite.Model.Execution.Dispatch.SelectExecutionRuleLaws
import all Belay.Sqlite.Model.Execution.State.Connection
import all Belay.Sqlite.Model.Execution.State.Output
import all Belay.Sqlite.Model.Execution.State.SqlState
import all Belay.Sqlite.Model.Execution.State.StatementExecutionLaws

public section

set_option doc.verso true

/-! The run rule of a SELECT (ADR 0027, D5): the run of a query that is no compound, with its
window bound, splits into the obligations of its phases. It has no window mismatch; it overflows
exactly when an aggregate fails ({lit}`Query.fails`); and it has no fault exactly when no
expression certainly or possibly fails ({lit}`Query.mustFail`, {lit}`Query.mayFail`). A statement
that the meaning does not cover also needs {lit}`SELECT DISTINCT` to keep the same records in every
order ({lit}`Query.distinctRecordsCertain`). -/

namespace Belay.Sqlite.Model

/-- For every connection, clock value, values, query that is no compound, subqueries, source
rows and query {lit}`bound` that the window binds to with the values: the query is ready
({name}`Connection.SelectReady`) when each counter that it reads is known, it has the source rows,
no nested subquery has a fallible call, the source does not possibly fail, and {lit}`bound` over
the source rows overflows in no valid arrangement of its calls
({name}`Resolved.Query.overflowOutcome` gives {lean}`some false`) and does not certainly or possibly
fail, and the meaning covers the statement ({name}`Resolved.Query.coveredWith`) or {lit}`bound`
keeps the same whole records, with their sort values, for {lit}`DISTINCT` in every order
({name}`Resolved.Query.distinctRecordsCertain`). For a query that is not an aggregate query, the
overflow premise holds by {lit}`rfl`. Assume block dispatch.
Proof sketch: {name}`Resolved.Query.run_clean_iff` in
the context of the statement, whose values are the given ones
({name}`Resolved.statementContext_parameters`), gives the run of the default certificate; the
readiness check then gives {name}`Resolved.Readiness.noneFails`. -/
theorem Connection.SelectReady.of_phases {connection : Connection} {value : Int} {parameters : List Value}
    {query : Resolved.Query} {subqueries : List Resolved.Query} {source : Resolved.SourceRows} {bound : Resolved.Query}
    (single : query.compound = none)
    (known : connection.state.counters.firstUnknown (Resolved.Statement.query query subqueries).counterReads = none)
    (found : query.source (connection.queryContextAt value parameters query subqueries) connection.state.database =
      some source)
    (plain : Resolved.subqueriesPlain (query.nestedSubqueries subqueries) = true)
    (sourceCertain : source.fault ≠ .may)
    (window : query.bindWindow parameters = some bound)
    (noOverflow : bound.overflowOutcome (connection.queryContextAt value parameters query
      subqueries)
      source.rows = some false)
    (noMustFail : bound.mustFail (connection.queryContextAt value parameters query subqueries) source.rows = false)
    (noMayFail : bound.mayFail (connection.queryContextAt value parameters query subqueries) source.rows = false)
    (settled : (query.coveredWith subqueries || bound.distinctRecordsCertain
      (connection.queryContextAt value parameters query subqueries) source.rows) = true)
    (dispatch : query.nestedAnswer subqueries
      (connection.queryContextAt value parameters query subqueries) connection.state.database none
      (query.runOn value (connection.state.counters.view
        (Resolved.Statement.query query subqueries).counterReads) parameters
          connection.state.database
        subqueries) = none := by rfl) :
    connection.SelectReady value parameters query subqueries source bound := by
  have bound' : query.bindWindow (connection.queryContextAt value parameters query
    subqueries).parameters = some bound := by simpa using window
  have clean := (Resolved.Query.run_clean_iff (connection.queryContextAt value parameters query
    subqueries) query source.rows single bound').mpr
    ⟨Resolved.Query.fails_of_overflowOutcome noOverflow
      (Resolved.BlockCertificate.arrangesGroups_of_valid
        (Resolved.BlockCertificate.valid_default (connection.queryContextAt value parameters query
          subqueries) bound source.rows)),
      noMustFail, noMayFail⟩
  have sourceNone : source.fault = .none := by
    cases fault : source.fault
    · rfl
    · exact absurd fault sourceCertain
    · exact absurd fault (Resolved.Query.source_fault_ne_must found)
  refine ⟨dispatch, known, found, plain, window, ?_, ?_⟩
  · exact Resolved.Query.readiness_clean found single bound' noOverflow sourceNone clean.1 clean.2.2
  · rw [Resolved.Query.distinctSettled_single source.rows single bound']
    exact settled

/-! The readiness of a calm query statement (ADR 0027, D5): a statement whose expressions have no
fallible call and read no clock and no counter ({lit}`Resolved.Statement.Calm`) evaluates in the
statement context of its values and subqueries ({lit}`Resolved.EvalContext.statement`), which is
the context of its values alone when it has no subqueries. Without subqueries its expressions have
no fault, and it is ready ({lit}`Connection.SelectReady`) when its source does not possibly fail,
no aggregate overflows in any arrangement of the rows, and its {lit}`DISTINCT` is certain. With
subqueries it is ready under an explicit premise that its expressions have no fault, when its window
binds to the values. -/

/-- For every connection, values and quiet statement of a query without subqueries
({name}`Resolved.Statement.Quiet`), the context of the query on the connection is the context of
the values ({name}`Resolved.EvalContext.bound`): the statement reads no counter, so the context
knows none. A calm statement is quiet ({name}`Resolved.Statement.Calm.quiet`); a quiet statement
can call a function that fails, such as {lit}`abs`. Proof sketch: the statement reads no counters
({name}`Resolved.Statement.Quiet.counterReads`), and the view of the counters for no read is no
counter. -/
theorem Connection.queryContext_of_quiet (connection : Connection) (parameters : List Value) (query : Resolved.Query)
    (quiet : (Resolved.Statement.query query []).Quiet) :
    connection.queryContext parameters query [] = Resolved.EvalContext.bound parameters := by
  simp only [Connection.queryContext, quiet.counterReads, Resolved.statementContext_nil, Counters.view_nil]
  exact Resolved.EvalContext.plain_bound parameters

/-- For every connection, values, query, subqueries and calm statement of the query with the
subqueries, the context of the query on the connection is the statement context of the values
over the database of the connection ({name}`Resolved.EvalContext.statement`): the statement reads no
counter, so the context knows none. Proof sketch: the statement reads no counters
({name}`Resolved.Statement.Calm.counterReads`), and the view of the counters for no read is no counter. -/
theorem Connection.queryContext_calm (connection : Connection) (parameters : List Value) (query : Resolved.Query)
    (subqueries : List Resolved.Query) (calm : (Resolved.Statement.query query subqueries).Calm) :
    connection.queryContext parameters query subqueries =
      Resolved.EvalContext.statement parameters connection.state.database subqueries := by
  simp only [Connection.queryContext, Connection.queryContextAt, calm.counterReads, Counters.view_nil]

/-- For every connection, values and calm statement of a query without subqueries, every expression of the
query has no fault over any row in the context of the query on the connection. Proof sketch: the context is
quiet ({name}`Resolved.EvalContext.plain_quiet`) and the expression has no fallible call
({name}`Resolved.Expr.fault_of_plain`). -/
theorem Resolved.Statement.Calm.faultless_nil {query : Resolved.Query} (calm : (Resolved.Statement.query query []).Calm)
    (connection : Connection) (parameters : List Value) :
    ∀ {rows : List (List Value)}, ∀ row ∈ [] :: rows, ∀ expression ∈ query.expressions,
      (expression.evaluate (connection.queryContext parameters query []) row).2 = .none := by
  intro rows row _ expression member
  have plain := calm.query_plain
  simp only [List.all_eq_true, Bool.not_eq_true'] at plain
  rw [Connection.queryContext_of_quiet connection parameters query calm.quiet]
  exact Resolved.Expr.fault_of_plain _ (Resolved.EvalContext.bound_quiet _)
    (Resolved.EvalContext.bound_certain _) row expression (plain expression member)

/-- Faultless rule: for every connection, values, calm statement of a query with subqueries, where
the query is no compound and its window binds to the query {lit}`bound` with the values
({name}`Resolved.Query.bindWindow`): when its source rows {lit}`source` in the statement context
({name}`Resolved.EvalContext.statement`) do not possibly fail, each expression of the query has no
fault in that context over the empty row and over each source row, no aggregate of {lit}`bound`
overflows over them in any arrangement of the rows ({name}`Resolved.Query.overflowOutcome` gives
{lean}`some false`), and the meaning covers the statement ({name}`Resolved.Query.coveredWith`) or
the {lit}`DISTINCT` of {lit}`bound` is certain over them
({name}`Resolved.Query.distinctRecordsCertain`), the statement is ready at the clock value 0 with
{lit}`bound` as the bound query ({name}`Connection.SelectReady`). For a query without a window
parameter, {lit}`bound` is the query ({name}`Resolved.Query.bindWindow_literal`). The subqueries
are free: the premise on the expressions is what the query needs of them. Assume block dispatch.
Proof sketch: {name}`Connection.SelectReady.of_phases`; the context is the statement context
({name}`Connection.queryContext_calm`), {lit}`bound` has the expressions of the query
({name}`Resolved.Query.bindWindow_some`), and expressions without a fault give no certain or
possible failure ({name}`Resolved.Query.mustFail_of_faultless`,
{name}`Resolved.Query.mayFail_of_faultless`). -/
theorem Connection.SelectReady.of_faultless (connection : Connection) (parameters : List Value)
    {query bound : Resolved.Query} {subqueries : List Resolved.Query} {source : Resolved.SourceRows}
    (calm : (Resolved.Statement.query query subqueries).Calm)
    (single : query.compound = none) (window : query.bindWindow parameters = some bound)
    (found : query.source (Resolved.EvalContext.statement parameters connection.state.database subqueries)
      connection.state.database = some source)
    (sourceCertain : source.fault ≠ .may)
    (faultless : ∀ row ∈ [] :: source.rows, ∀ expression ∈ query.expressions,
      (expression.evaluate (Resolved.EvalContext.statement parameters connection.state.database subqueries) row).2 =
        .none)
    (noOverflow : bound.overflowOutcome
      (Resolved.EvalContext.statement parameters connection.state.database subqueries) source.rows =
        some false)
    (settled : (query.coveredWith subqueries || bound.distinctRecordsCertain
      (Resolved.EvalContext.statement parameters connection.state.database subqueries)
        source.rows) = true)
    (dispatch : query.nestedAnswer subqueries (connection.queryContext parameters query subqueries)
      connection.state.database none (query.runOn 0
        (connection.state.counters.view (Resolved.Statement.query query subqueries).counterReads)
        parameters connection.state.database subqueries) = none := by rfl) :
    connection.SelectReady 0 parameters query subqueries source bound := by
  have context : connection.queryContextAt 0 parameters query subqueries =
      Resolved.EvalContext.statement parameters connection.state.database subqueries :=
    Connection.queryContext_calm connection parameters query subqueries calm
  obtain ⟨limit, offset, shape⟩ := Resolved.Query.bindWindow_some parameters query bound window
  have expressions : bound.expressions = query.expressions := by rw [shape, Resolved.Query.expressions_window]
  have plain := calm.query_plain
  rw [← expressions] at faultless plain
  refine Connection.SelectReady.of_phases single (calm.firstUnknown _) (by rw [context]; exact found)
    calm.subqueries_plain sourceCertain window
    (by rw [context]; exact noOverflow) (by rw [context]; exact Resolved.Query.mustFail_of_faultless _ bound _ faultless)
    (by rw [context]; exact Resolved.Query.mayFail_of_faultless _ bound _ plain faultless)
    (by rw [context]; exact settled) dispatch

/-- For every connection, values and calm statement of a query that is no compound, has no window
parameter and has no subqueries: when its source rows {lit}`source` in the context of the values
({name}`Resolved.EvalContext.bound`) do not possibly fail, no aggregate overflows over them in any
arrangement of the rows ({name}`Resolved.Query.overflowOutcome` gives {lean}`some false`), and the
meaning covers the statement ({name}`Resolved.Query.coveredWith`) or its {lit}`DISTINCT` is certain
over them ({name}`Resolved.Query.distinctRecordsCertain`), the statement is ready at the clock value
0 with the query itself as the bound query ({name}`Connection.SelectReady`). Proof sketch:
{name}`Connection.SelectReady.of_faultless`; calm expressions have no fault in the context of the
values ({name}`Resolved.Statement.Calm.faultless_nil`). -/
theorem Connection.SelectReady.of_calm (connection : Connection) (parameters : List Value) {query : Resolved.Query}
    {source : Resolved.SourceRows} (calm : (Resolved.Statement.query query []).Calm)
    (single : query.compound = none) (limitParameter : query.limitParameter = none)
    (offsetParameter : query.offsetParameter = none)
    (found : query.source (Resolved.EvalContext.bound parameters) connection.state.database = some source)
    (sourceCertain : source.fault ≠ .may)
    (noOverflow : query.overflowOutcome (Resolved.EvalContext.bound parameters) source.rows = some
      false)
    (settled : (query.coveredWith [] ||
      query.distinctRecordsCertain (Resolved.EvalContext.bound parameters) source.rows) = true) :
    connection.SelectReady 0 parameters query [] source query := by
  have faultless := calm.faultless_nil connection parameters (rows := source.rows)
  rw [Connection.queryContext_calm connection parameters query [] calm] at faultless
  have context : Resolved.EvalContext.statement parameters connection.state.database [] =
      Resolved.EvalContext.bound parameters :=
    (connection.queryContext_calm parameters query [] calm).symm.trans
      (connection.queryContext_of_quiet parameters query calm.quiet)
  rw [← context] at found noOverflow settled
  exact Connection.SelectReady.of_faultless connection parameters calm single
    (Resolved.Query.bindWindow_literal parameters query limitParameter offsetParameter) found sourceCertain faultless
    noOverflow settled (Resolved.Query.nestedAnswer_nil _ _ _ _ _ (Resolved.statementContext_aggregates _ _ _ _ _ _))

/-- Calm unordered output rule: for every clock, index, connection, values and calm statement of a
query without subqueries that is no compound and has no window parameter, no {lit}`ORDER BY`, no
{lit}`OFFSET` and no {lit}`LIMIT`: when its source rows {lit}`source` in the context of the values
({name}`Resolved.EvalContext.bound`) do not possibly fail, no aggregate overflows over them in any
arrangement of the rows ({name}`Resolved.Query.overflowOutcome` gives {lean}`some false`), the
meaning covers the statement ({name}`Resolved.Query.coveredWith`) or its {lit}`DISTINCT` is
certain over them ({name}`Resolved.Query.distinctRecordsCertain`), and the
statement has no permitted output ({name}`Resolved.Query.permittedOn`), the output of its step is
the result rows of the query
over the source rows as one bag ({name}`Output.bag`), whatever the clock. Proof sketch:
{name}`Connection.SelectReady.of_calm` and {name}`resolvedStepOutput_select_unordered`; a calm
statement runs at the clock value 0, in the context of the values
({name}`Connection.queryContext_of_quiet`). -/
theorem resolvedStepOutput_calm_unordered (clock : Option Clock) (index : Nat) (connection : Connection)
    (parameters : List Value) {query : Resolved.Query} {source : Resolved.SourceRows}
    (calm : (Resolved.Statement.query query []).Calm) (single : query.compound = none)
    (limitParameter : query.limitParameter = none) (offsetParameter : query.offsetParameter = none)
    (unordered : query.orderBy = []) (noOffset : query.offset = 0) (noLimit : query.limit = none)
    (found : query.source (Resolved.EvalContext.bound parameters) connection.state.database = some source)
    (sourceCertain : source.fault ≠ .may)
    (noOverflow : query.overflowOutcome (Resolved.EvalContext.bound parameters) source.rows = some
      false)
    (settled : (query.coveredWith [] ||
      query.distinctRecordsCertain (Resolved.EvalContext.bound parameters) source.rows) = true)
    (listed : query.permittedOn 0
      (connection.state.counters.view (Resolved.Statement.query query []).counterReads)
      parameters connection.state.database [] = none) :
    resolvedStepOutput clock index connection parameters (.query query []) =
      Output.bag (query.results (Resolved.EvalContext.bound parameters) source.rows) := by
  have ready := Connection.SelectReady.of_calm connection parameters calm single limitParameter offsetParameter
    found sourceCertain noOverflow settled
  rw [resolvedStepOutput_select_unordered clock index connection parameters
    (by simp [statementClock, calm.readsClock]) ready listed unordered noOffset noLimit]
  have context := Connection.queryContext_of_quiet connection parameters query calm.quiet
  exact congrArg (fun context => Output.bag (query.results context source.rows)) context

/-- Error-free rule: for every connection, values and query statement that is calm
({name}`Resolved.Statement.Calm`), whose query is no compound and has no window parameter, whose
source {lit}`source` is found, whose expressions have no fault over the empty row and over each source
row in the context of the statement, whose aggregates do not overflow over the source rows
({name}`Resolved.Query.fails`), the output of its step is no error. The source rows may
have a fault, and a statement may be refused: the output is then no error, and it may be
unmodeled. A query without aggregate meets the last premise by {lit}`rfl`. Assume block dispatch.
Proof sketch:
{name}`resolvedStepOutput_query_isError` with the run of {name}`Resolved.Query.run_of_faultless`, which
has no fault, no overflow and no mismatch. -/
theorem resolvedStepOutput_not_isError_of_faultless (index : Nat) (connection : Connection)
    (parameters : List Value) {query : Resolved.Query} {subqueries : List Resolved.Query}
    {source : Resolved.SourceRows} (calm : (Resolved.Statement.query query subqueries).Calm)
    (single : query.compound = none) (limitParameter : query.limitParameter = none)
    (offsetParameter : query.offsetParameter = none)
    (found : query.source (connection.queryContext parameters query subqueries) connection.state.database = some source)
    (faultless : ∀ row ∈ [] :: source.rows, ∀ expression ∈ query.expressions,
      (expression.evaluate (connection.queryContext parameters query subqueries) row).2 = .none)
    (noOverflow :
      query.fails (connection.queryContext parameters query subqueries) source.rows = false)
    (dispatch : query.nestedAnswer subqueries (connection.queryContext parameters query subqueries)
      connection.state.database none (query.runOn 0
        (connection.state.counters.view (Resolved.Statement.query query subqueries).counterReads)
        parameters connection.state.database subqueries) = none := by rfl) :
    (resolvedStepOutput none index connection parameters (.query query subqueries)).isError = false := by
  have isError := resolvedStepOutput_query_isError index connection parameters query subqueries source
    calm.readsClock (calm.firstUnknown _) dispatch found
  rw [Resolved.Query.run_of_faultless _ single limitParameter offsetParameter calm.query_plain faultless
    noOverflow] at isError
  simpa using isError

/-! The context of a statement with one subquery (ADR 0017, S4): for a calm statement, subquery 0
of its context is the run of the subquery in the context of the values. The statement
{lit}`SELECT 1 WHERE c` with the one subquery {lit}`SELECT e FROM t WHERE p` is calm when {lit}`c`,
{lit}`p` and {lit}`e` are calm, and quiet when they are quiet; with the count query {lit}`SELECT count(*) FROM t WHERE p` as its subquery, it is
calm when both conditions are calm. -/

/-- For every connection, values, query and calm statement of the query with one subquery, subquery 0 of the context
of the statement on the connection, for an outer row, is the run of that subquery
({name}`Resolved.Query.subqueryRun`) in the context of the values, over the database of the connection. Proof
sketch: simplify the statement context using the calm counter-read condition, then unfold
{name}`Resolved.subqueryContext`. -/
theorem Connection.queryContext_subquery_zero (connection : Connection) (parameters : List Value)
    (query inner : Resolved.Query) (calm : (Resolved.Statement.query query [inner]).Calm) (outer : List Value) :
    (connection.queryContext parameters query [inner]).subqueries 0 outer =
      inner.subqueryRun (Resolved.EvalContext.bound parameters) connection.state.database outer := by
  rw [Connection.queryContext_calm connection parameters query [inner] calm]
  exact Resolved.EvalContext.statement_one parameters connection.state.database inner outer

end Belay.Sqlite.Model
