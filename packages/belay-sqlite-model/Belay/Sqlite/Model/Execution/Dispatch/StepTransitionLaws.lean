module

public import Belay.Sqlite.Model.Execution.Dispatch.OutputSemantics
public import Belay.Sqlite.Model.Execution.Dispatch.ScriptExecution
public import Belay.Sqlite.Model.Execution.Dispatch.ScriptRun
public import Belay.Sqlite.Model.Execution.Dispatch.StepSemantics
public import Belay.Sqlite.Model.Execution.State.SqlState
public import Belay.Sqlite.Model.Query.Exec
import all Belay.Sqlite.Model.Execution.Dispatch.ConnectionStep
import all Belay.Sqlite.Model.Execution.Dispatch.OutputSemantics
import all Belay.Sqlite.Model.Execution.Dispatch.ScriptExecution
import all Belay.Sqlite.Model.Execution.Dispatch.ScriptOutcomeLaws
import all Belay.Sqlite.Model.Execution.Dispatch.ScriptRun
import all Belay.Sqlite.Model.Execution.Dispatch.StepSemantics
import all Belay.Sqlite.Model.Execution.Dispatch.SuccessfulScriptEffectsLaws
import all Belay.Sqlite.Model.Execution.Frame.ReadOnlyShelterLaws
import all Belay.Sqlite.Model.Execution.State.Connection
import all Belay.Sqlite.Model.Execution.State.Output
import all Belay.Sqlite.Model.Execution.State.SqlState

public section

set_option doc.verso true

/-! When a step continues (ADR 0017, S6). The step laws of the schema and transaction statements say what a
step does if it continues. A proof of success also needs the other direction: that the model describes the
statement, so that the step continues. This module gives the general form for a statement without further
executions: the step continues when the statement resolves, has a clock value, reads only known counters, has
a ready run without alternatives, and the output of the run is not a stop of the model. -/

namespace Belay.Sqlite.Model

/-- For every clock value, parameters, statement that is no query, state, run, transition and initial
database: if the transition does not halt with the stop of the model, and the statement has an output for the
run, then the output of the step is not a stop of the model. In plain words, a statement other than a query
that the model runs gives an output that lets the run go on. Proof sketch: unfold the output; the halt cases
give an error, and the other case gives rows or a count of changes. -/
theorem Output.ofStep_ne_unmodeled (clock : Int) (parameters : List Value) (statement : Resolved.Statement)
    (before : SqlState) (run : StatementRun) (transition : SqlTransition) (initial : Option Database)
    (notQuery : ∀ query subqueries, statement ≠ .query query subqueries)
    (calm : haltError transition ≠ some .unmodeled)
    (output : (statementOutput clock parameters statement before run transition).isSome = true) :
    ∀ reason, Output.ofStep clock parameters statement before run transition initial ≠ .unmodeled reason := by
  intro reason
  obtain ⟨found, hasOutput⟩ := Option.isSome_iff_exists.mp output
  unfold Output.ofStep
  cases halted : haltError transition with
  | none =>
    cases statement
    case query query subqueries => exact absurd rfl (notQuery query subqueries)
    case createView => (simp [hasOutput] <;> split <;> simp [Output.bag])
    case createTable => (simp [hasOutput] <;> split <;> simp [Output.bag])
    case createTableAs => (simp [hasOutput] <;> split <;> simp [Output.bag])
    case createIndex => (simp [hasOutput] <;> split <;> simp [Output.bag])
    case createTrigger => (simp [hasOutput] <;> split <;> simp [Output.bag])
    case addColumn => (simp [hasOutput] <;> split <;> simp [Output.bag])
    case drop => (simp [hasOutput] <;> split <;> simp [Output.bag])
    case rewrite => (simp [hasOutput] <;> split <;> simp [Output.bag])
    case dropColumn => (simp [hasOutput] <;> split <;> simp [Output.bag])
    case begin => (simp [hasOutput] <;> split <;> simp [Output.bag])
    case commit => (simp [hasOutput] <;> split <;> simp [Output.bag])
    case rollback => (simp [hasOutput] <;> split <;> simp [Output.bag])
    case insert => (simp [hasOutput] <;> split <;> simp [Output.bag])
    case update => (simp [hasOutput] <;> split <;> simp [Output.bag])
    case upsert => (simp [hasOutput] <;> split <;> simp [Output.bag])
    case insertSelect => (simp [hasOutput] <;> split <;> simp [Output.bag])
    case delete => (simp [hasOutput] <;> split <;> simp [Output.bag])
    case prepareError => (simp [hasOutput] <;> split <;> simp [Output.bag])
    case setting => (simp [hasOutput] <;> split <;> simp [Output.bag])
  | some failure =>
    rw [halted] at calm
    cases failure <;> simp_all
    done

/-- If a statement resolves, has a clock value, and its run is ready, has no alternative
execution, and gives a modeled output, then {name}`runScriptStep` continues
with no further executions. Proof sketch: readiness implies that every counter read is known.
Unfold the step and use the premises to rule out each stop. -/
theorem runScriptStep_continues {context : ResolveContext} {clock : Option Clock} {index : Nat}
    {connection : Connection} {statement : Syntax.Statement} {parameters : List Value}
    {resolved : Resolved.Statement} {after : ResolveState} {value : Int}
    (found : resolveStatement context connection.resolveState statement = .ok (resolved, after))
    (timed : statementClock clock index resolved = some value)
    (ready : (connection.state.statementRun value parameters resolved).ready = true)
    (single : (connection.state.statementRun value parameters resolved).alternatives = [])
    (modeled : ∀ reason, Output.ofStep value parameters resolved connection.state
      (connection.state.statementRun value parameters resolved)
      (advanceRun index resolved connection.state (connection.state.statementRun value parameters resolved)) ≠
        .unmodeled reason) :
    ∃ output next, runScriptStep context clock index connection statement parameters = .continued output next [] := by
  have known : connection.state.counters.firstUnknown resolved.counterReads = none := by
    simpa [SqlState.statementRun] using (Bool.and_eq_true_iff.mp ready).2
  simp only [runScriptStep, runScriptStepWith, found, timed, known, ready, Bool.not_true, Bool.false_eq_true,
    ite_false, ranScriptStep]
  split
  · rename_i reason same
    exact absurd same (modeled reason)
  all_goals
    simp only [StatementExecution.ofAlternatives, single, List.mapM_nil, Except.map, pure, Except.pure,
      List.map_nil, RunStep.withOthers]
    exact ⟨_, _, rfl⟩

/-! The success direction of one step for every ordinary statement (ADR 0017, S6). A statement that
resolves, has a clock value, reads only known counters, has a ready run without alternatives that succeeds
with a database, and has an output for that run, makes the step continue without an error and with that
database. -/

/-- For every context, clock, index, connection, statement and values that resolve to a statement that
is neither a control statement nor a query, with a clock value, whose run is ready,
has no alternative execution and succeeds with a database, and which has an output for that run
({name}`statementOutput` is some): the step continues with an output that is no error and with no further
execution, and the next connection is the connection with that database and the counters after the counts
of the run. Clock, snapshot and settings stay. Proof sketch: the output is not a stop of the model, so
{name}`runScriptStep_continues` gives the step; the transition does not halt, so the output is no error
({name}`Output.ofStep_isError_of_noHalt`); {name}`runScriptStep_effect` reads the next connection. -/
theorem runScriptStep_ordinary_ok {context : ResolveContext} {clock : Option Clock} {index : Nat}
    {connection : Connection} {statement : Syntax.Statement} {parameters : List Value}
    {resolved : Resolved.Statement} {after : ResolveState} {value : Int} {database : Database}
    (found : resolveStatement context connection.resolveState statement = .ok (resolved, after))
    (ordinary : resolved.isControl = false) (notQuery : ∀ query subqueries, resolved ≠ .query query subqueries)
    (timed : statementClock clock index resolved = some value)
    (ready : (connection.state.statementRun value parameters resolved).ready = true)
    (single : (connection.state.statementRun value parameters resolved).alternatives = [])
    (effect : (connection.state.statementRun value parameters resolved).effect = .ok database)
    (described : (statementOutput value parameters resolved connection.state
      (connection.state.statementRun value parameters resolved)
      ((connection.state.publish index (.ok database)).counted
        (connection.state.statementRun value parameters resolved).counts)).isSome = true) :
    ∃ output next, runScriptStep context clock index connection statement parameters = .continued output next [] ∧
      output.isError = false ∧
      next = { connection with state := { connection.state with
        database := database
        counters := connection.state.counters.apply
          (connection.state.statementRun value parameters resolved).counts } } := by
  have calm : haltError ((connection.state.publish index (.ok database)).counted
      (connection.state.statementRun value parameters resolved).counts) = none := by
    simp [SqlTransition.counted, SqlState.publish, haltError]
  obtain ⟨output, next, step⟩ := runScriptStep_continues found timed ready single fun reason => by
    rw [advanceRun_ordinary index _ connection.state _ ordinary, effect]
    exact Output.ofStep_ne_unmodeled _ _ _ _ _ _ _ notQuery (by rw [calm]; nofun) described reason
  have noError : output.isError = false := by
    obtain ⟨resolved', after', value', same, timed', -, -, ofStep, -⟩ := runScriptStep_continued_spec step
    rw [found] at same
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj same)
    rw [timed] at timed'
    obtain rfl := Option.some.inj timed'
    rw [← ofStep, advanceRun_ordinary index _ connection.state _ ordinary, effect]
    exact Output.ofStep_isError_of_noHalt _ _ _ _ _ _ _ notQuery calm
  obtain ⟨value', database', timed', effect', nextEq⟩ := runScriptStep_effect found ordinary step noError
  rw [timed] at timed'
  obtain rfl := Option.some.inj timed'
  rw [effect] at effect'
  obtain rfl := Except.ok.inj effect'
  exact ⟨output, next, step, noError, nextEq⟩

end Belay.Sqlite.Model
