module

public import Belay.Sqlite.Model.Execution.Claims.ScriptPermits
public import Belay.Sqlite.Model.Execution.Dispatch.OutputSemantics
public import Belay.Sqlite.Model.Execution.Dispatch.ScriptExecution
public import Belay.Sqlite.Model.Execution.Dispatch.ScriptRun
public import Belay.Sqlite.Model.Execution.Dispatch.StepSemantics
public import Belay.Sqlite.Model.Execution.State.Connection
public import Belay.Sqlite.Model.Query.Exec
import Belay.Sqlite.Model.Query.Eval.StatementContextLaws
import all Belay.Sqlite.Model.Execution.Claims.ScriptPermits
import all Belay.Sqlite.Model.Execution.Dispatch.ConnectionStep
import all Belay.Sqlite.Model.Execution.Dispatch.InsertSelectAlternativesLaws
import all Belay.Sqlite.Model.Execution.Dispatch.OutputSemantics
import all Belay.Sqlite.Model.Execution.Dispatch.ScriptExecution
import all Belay.Sqlite.Model.Execution.Dispatch.ScriptOutcomeLaws
import all Belay.Sqlite.Model.Execution.Dispatch.ScriptRun
import all Belay.Sqlite.Model.Execution.Dispatch.StepSemantics
import all Belay.Sqlite.Model.Execution.State.Connection
import all Belay.Sqlite.Model.Execution.State.Output
import all Belay.Sqlite.Model.Execution.State.ScriptRunAllLaws
import all Belay.Sqlite.Model.Execution.State.SqlState

public section

set_option doc.verso true

/-! The output of one statement of a run, in terms of the steps of its run (ADR 0017, S4): the
output that {name}`Belay.Sqlite.Model.runScriptStep` gives is the reason of a restriction, the
reason of a clock read or of an unknown counter, the reason of a statement that fails the support
check, or {name}`Belay.Sqlite.Model.Output.ofStep` of the statement's run and transition. -/

namespace Belay.Sqlite.Model

/-- The output of a step of a run: the output of the model's own execution of a statement that ran,
or {name}`Output.unmodeled` with the reason why the run ended at the statement. -/
def RunStep.output : RunStep → Output
  | .continued output _ _ => output
  | .ended reason => .unmodeled reason

/-- For every step whose output is not {name}`Output.permitted`, the step permits no result
besides its raw output ({name}`runScriptPermits`). So two such steps with equal outputs have equal
predicates of permitted results: both are false. Proof sketch: only the case
{lit}`.continued (.permitted _) _ _` of the definition holds for a result. -/
theorem runScriptPermits_of_not_permitted {context : ResolveContext} {clock : Option Clock}
    {index : Nat} {connection : Connection} {statement : Syntax.Statement} {parameters : List Value}
    (listed : (runScriptStep context clock index connection statement parameters).output.isPermitted
      = false) (result : Bags.Ranked (List Value)) :
    ¬ runScriptPermits context clock index connection statement parameters result := by
  unfold runScriptPermits
  generalize runScriptStep context clock index connection statement parameters = step at listed ⊢
  cases step with
  | ended _ => simp
  | continued output _ _ => cases output <;> simp_all [RunStep.output, Output.isPermitted]

/-- For two steps with equal outputs that are not {name}`Output.permitted`, at any inputs, the
predicates of permitted results ({name}`runScriptPermits`) agree: both are false. This gives the
premise of equal predicates of the laws that compare two steps (ADR 0035 D9) for such steps. For
two steps whose output is {name}`Output.permitted`, equal outputs do not give equal predicates,
because two queries with different meanings can have the same sample.
Proof sketch: {name}`runScriptPermits_of_not_permitted` for each step. -/
theorem runScriptPermits_iff_of_output_eq {context : ResolveContext}
    {firstClock secondClock : Option Clock} {firstIndex secondIndex : Nat}
    {firstConnection secondConnection : Connection} {first second : Syntax.Statement}
    {firstParameters secondParameters : List Value}
    (same :
        (runScriptStep context firstClock firstIndex firstConnection first firstParameters).output =
      (runScriptStep context secondClock secondIndex secondConnection second
          secondParameters).output)
    (listed : (runScriptStep context firstClock firstIndex firstConnection first
      firstParameters).output.isPermitted = false)
    (result : Bags.Ranked (List Value)) :
    runScriptPermits context firstClock firstIndex firstConnection first firstParameters result ↔
      runScriptPermits context secondClock secondIndex secondConnection second secondParameters
        result :=
  iff_of_false (runScriptPermits_of_not_permitted listed result)
    (runScriptPermits_of_not_permitted (same ▸ listed) result)

/-- For every step with a row output, if each continuing result has the given
connection and no further execution, the full step continues with those rows,
that connection and no further executions. Proof sketch: a stopped step gives an
unmodeled output. In the continuing case substitute the specified frame and rows. -/
theorem RunStep.eq_of_rows {step : RunStep} {connection : Connection} {rows : Bags.Ranked (List Value)}
    (frame : ∀ output next others, step = .continued output next others → others = [] ∧ next = connection)
    (output : step.output = .rows rows) : step = .continued (.rows rows) connection [] := by
  cases step with
  | ended reason => cases output
  | continued out next others =>
    obtain ⟨rfl, rfl⟩ := frame out next others rfl
    cases output
    rfl

/-- For every statement that ran with a run whose alternative executions all have an output, its step
({name}`ranScriptStep`) has the output of {name}`Output.ofStep`. Proof sketch: an output other than
{name}`Output.unmodeled` continues with it, and {name}`Output.unmodeled` ends the run with the same
output; no further execution ends the run, because each has an output. -/
theorem ranScriptStep_output (index : Nat) (parameters : List Value) (connection : Connection) (resolved : Resolved.Statement)
    (after : ResolveState) (value : Int) (run : StatementRun) (transition : SqlTransition) (listed : ∃ further, StatementExecution.ofAlternatives index parameters connection resolved after value run = .ok further) :
    (ranScriptStep index parameters connection resolved after value run transition).output =
      Output.ofStep value parameters resolved connection.state run transition := by
  unfold ranScriptStep
  obtain ⟨further, ok⟩ := listed
  simp only [ok, Except.map]
  split <;> simp_all [RunStep.output, RunStep.withOthers]

/-- For every context, clock, index, connection, statement and values, the output of the step
({name}`runScriptStep`) is {name}`Output.unmodeled` with the reason of the restriction when
resolution refuses the statement, and otherwise {name}`resolvedStepOutput` of the resolved
statement. Proof sketch: unfold the step and follow its cases; the cases that end the run give
{name}`Output.unmodeled`, and the others {name}`ranScriptStep_output`, where a run that passes the support
check has an execution for each alternative ({name}`StatementExecution.ofAlternatives_ok_of_ready`). -/
theorem runScriptStep_output (context : ResolveContext) (clock : Option Clock) (index : Nat) (connection : Connection)
    (statement : Syntax.Statement) (parameters : List Value) :
    (runScriptStep context clock index connection statement parameters).output =
      match resolveStatement context connection.resolveState statement with
      | .error restriction => .unmodeled restriction.reason
      | .ok (resolved, _) => resolvedStepOutput clock index connection parameters resolved := by
  unfold runScriptStep runScriptStepWith
  cases found : resolveStatement context connection.resolveState statement with
  | error restriction => simp [RunStep.output]
  | ok pair =>
    obtain ⟨resolved, after⟩ := pair
    simp only []
    unfold resolvedStepOutput
    cases statementClock clock index resolved with
    | none => simp [RunStep.output]
    | some value =>
      simp only []
      cases connection.state.counters.firstUnknown resolved.counterReads with
      | some kind => simp [RunStep.output]
      | none =>
        simp only []
        split
        · simp [RunStep.output]
        · rename_i ready
          rw [ranScriptStep_output _ _ _ _ _ _ _ _
            (StatementExecution.ofAlternatives_ok_of_ready _ _ _ _ _ _ (by simpa using ready))]

/-- For any successfully resolved statement and any clock, index and parameter values, the
step output is the output of that resolved statement on the actual connection. Proof sketch:
substitute the resolution into the all-kinds projection {name}`runScriptStep_output`. -/
theorem runScriptStep_output_of_resolved {context : ResolveContext} {connection : Connection}
    {statement : Syntax.Statement} {resolved : Resolved.Statement} {after : ResolveState}
    {clock : Option Clock} {index : Nat} {parameters : List Value}
    (found : resolveStatement context connection.resolveState statement = .ok (resolved, after)) :
    (runScriptStep context clock index connection statement parameters).output =
      resolvedStepOutput clock index connection parameters resolved := by
  simp only [runScriptStep_output, found]

/-- At every context, clock, index, connection, statement and list of parameters, a resolution
state equal to the connection's gives its step output via {name}`statementOutputAt`. Proof sketch:
substitute the state in {name}`runScriptStep_output`. -/
theorem runScriptStep_output_at {context : ResolveContext} {schema : ResolveState} {statement : Syntax.Statement}
    {clock : Option Clock} {index : Nat} {connection : Connection} {parameters : List Value}
    (same : connection.resolveState = schema) :
    (runScriptStep context clock index connection statement parameters).output =
      statementOutputAt context schema statement clock index connection parameters := by
  subst schema
  exact runScriptStep_output ..

/-- For every context, clock, index, connection, statement, values and later statements, the first
output of the run of a script that starts with that statement is the output of its step. Proof
sketch: a step that ends the run is the only output, and a step that continues puts its output
first. -/
theorem runScriptFrom_head_cons (context : ResolveContext) (clock : Option Clock) (index : Nat)
    (connection : Connection) (statement : Syntax.Statement) (parameters : List Value)
    (rest : List (Syntax.Statement × List Value)) :
    (runScriptFrom context clock index connection ((statement, parameters) :: rest)).outputs.head? =
      some (runScriptStep context clock index connection statement parameters).output := by
  unfold runScriptFrom
  cases runScriptStep context clock index connection statement parameters <;> simp [RunStep.output]

/-! The output of a query statement in the terms of its query (ADR 0017, S4): the error that its
run gives, or the output of the results that SQLite may give for it. A query statement that the
model describes gives {lit}`Resolved.Query.outputOn`, and one that it does not describe gives
{name}`Belay.Sqlite.Model.Output.unmodeled`. -/

/-- The output of a resolved SELECT at the supplied clock, counters, bindings and database.
A linked refusal gives an unmodeled output. A definite linked failure gives its error.
A successful linked answer gives its listed rankings or a permitted sample. For block
dispatch, {name}`queryEffect` selects the error, {name}`Resolved.Query.permittedOn` gives
the sample, or {name}`Resolved.Query.possibleOn` supplies the listing. For example, a
single literal row has one ranking. Use an empty list for a statement without subqueries. -/
def Resolved.Query.outputOn (query : Resolved.Query) (clock : Int) (counters : Counters) (parameters : List Value)
    (database : Database) (subqueries : List Resolved.Query) : Belay.Sqlite.Model.Output :=
  let ran := query.runOn clock counters parameters database subqueries
  let ctx := Resolved.statementContext clock counters parameters database subqueries
  match dispatchedEffect database ran (query.nestedAnswer subqueries ctx database none ran) with
  | .error (failure, _) => Belay.Sqlite.Model.Output.error failure.primaryCode
  | .ok _ =>
    match query.permittedOn clock counters parameters database subqueries with
    | some sample => Belay.Sqlite.Model.Output.permitted sample
    | none => match query.possibleOn clock counters parameters database subqueries with
      | some results => Belay.Sqlite.Model.Output.ofResults results
      | none => Belay.Sqlite.Model.Output.unmodeled "the model gives no result for this query"

/-- For every query, subqueries, clock value, index, values and state, and every run of the statement
whose effect is {name}`dispatchedEffect`, the output of the statement from its run and
its transition ({name}`Output.ofStep`) is the output of the query ({name}`Resolved.Query.outputOn`)
with the counters that the statement reads. Proof sketch: a query changes nothing, so its
transition continues, or halts with the error of its effect ({name}`haltError_failed`); the cases of
the effect are the cases of the output. -/
theorem Output.ofStep_query (query : Resolved.Query) (subqueries : List Resolved.Query) (clock : Int) (index : Nat)
    (parameters : List Value) (state : SqlState) (run : StatementRun)
    (effect : let counts := state.counters.view (Resolved.Statement.query query
      subqueries).counterReads
      let ran := query.runOn clock counts parameters state.database subqueries
      let ctx := Resolved.statementContext clock counts parameters state.database subqueries
      run.effect = dispatchedEffect state.database ran
        (query.nestedAnswer subqueries ctx state.database none ran)) :
    Output.ofStep clock parameters (.query query subqueries) state run
      (advanceRun index (.query query subqueries) state run) =
    query.outputOn clock (state.counters.view (Resolved.Statement.query query subqueries).counterReads) parameters
      state.database subqueries := by
  dsimp only at effect
  unfold Output.ofStep advanceRun advanceWith Resolved.Query.outputOn
  simp only [possibleOutput, effect]
  generalize state.counters.view (Resolved.Statement.query query subqueries).counterReads = counts
  generalize query.runOn clock counts parameters state.database subqueries = ran
  generalize query.nestedAnswer subqueries _ state.database none ran = answer
  cases answer <;> (try (rename_i a; cases a))
  all_goals simp only [dispatchedEffect]
  all_goals try (solve | simp [SqlState.publish, SqlTransition.counted, haltError_failed])
  all_goals try (solve | simp [SqlState.publish, SqlTransition.counted, haltError]; rfl)
  all_goals cases ran with
    | none => simp [queryEffect, SqlState.publish, SqlTransition.counted, haltError]; rfl
    | some pair =>
      obtain ⟨src, r⟩ := pair
      by_cases mm : r.mismatch = true
      · simp [queryEffect, mm, SqlState.publish, SqlTransition.counted, haltError_failed]
      by_cases ov : r.overflow = true
      · simp [queryEffect, mm, ov, SqlState.publish, SqlTransition.counted, haltError_failed]
      by_cases ff : (r.fault == Resolved.Fault.must) = true
      · simp [queryEffect, mm, ov, ff, SqlState.publish, SqlTransition.counted, haltError_failed]
      simp [queryEffect, mm, ov, ff, SqlState.publish, SqlTransition.counted, haltError]
      rfl

/-! Query evaluation on a connection when the source rows are known. -/

/-- The context in which a query statement evaluates its query on the connection at a clock value:
the counters that the statement reads, the values bound to its parameters, the database of the
connection and the subqueries ({name}`Resolved.statementContext`). -/
abbrev Connection.queryContextAt (connection : Connection) (value : Int) (parameters : List Value)
    (query : Resolved.Query) (subqueries : List Resolved.Query) : Resolved.EvalContext :=
  Resolved.statementContext value
    (connection.state.counters.view (Resolved.Statement.query query subqueries).counterReads)
    parameters connection.state.database subqueries

/-- The context in which a query statement evaluates its query on the connection, without a clock:
{name}`Connection.queryContextAt` at the clock value 0. -/
abbrev Connection.queryContext (connection : Connection) (parameters : List Value) (query : Resolved.Query)
    (subqueries : List Resolved.Query) : Resolved.EvalContext :=
  connection.queryContextAt 0 parameters query subqueries

/-- For every query statement whose query has source rows {lit}`source`, the run of the query on the
connection is the run over these rows. Proof sketch: specialize {name}`Resolved.Query.runOn_of_source`
with the hypothesis {lit}`found`. -/
theorem Connection.runOn_of_found (connection : Connection) (parameters : List Value) (query : Resolved.Query)
    (subqueries : List Resolved.Query) (source : Resolved.SourceRows)
    (found : query.source (connection.queryContext parameters query subqueries) connection.state.database = some source) :
    query.runOn 0 (connection.state.counters.view (Resolved.Statement.query query subqueries).counterReads)
      parameters connection.state.database subqueries =
      some (source, query.run (connection.queryContext parameters query subqueries) source.rows) := by
  exact query.runOn_of_source _ _ _ _ _ _ _ found

end Belay.Sqlite.Model
