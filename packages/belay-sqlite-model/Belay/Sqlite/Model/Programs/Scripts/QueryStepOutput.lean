import Belay.Sqlite.Model.Programs.Scripts.ScriptRunSingleton
import Belay.Sqlite.Model.Programs.Scripts.InsertSelectAlternatives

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

/-- For two steps with equal outputs, at any inputs, the predicates of permitted results agree.
This is the premise of equal predicates of the laws that compare two steps (ADR 0035 D9). It
holds for the predicate of this revision, which reads only the output: no result for an output
that is not {name}`Output.permitted`, and every canonical result for one that is. The commit that
narrows {name}`runScriptPermits` to the meaning of the query must prove the premise again, from
the equal meanings of the two steps, where it uses this law. Proof sketch: split both
predicates on the step; equal outputs select the same case. -/
theorem runScriptPermits_iff_of_output_eq {context : ResolveContext}
    {firstClock secondClock : Option Clock} {firstIndex secondIndex : Nat}
    {firstConnection secondConnection : Connection} {first second : Syntax.Statement}
    {firstParameters secondParameters : List Value}
    (same :
        (runScriptStep context firstClock firstIndex firstConnection first firstParameters).output =
      (runScriptStep context secondClock secondIndex secondConnection second
          secondParameters).output)
    (result : Bags.Ranked (List Value)) :
    runScriptPermits context firstClock firstIndex firstConnection first firstParameters result ↔
      runScriptPermits context secondClock secondIndex secondConnection second secondParameters
        result := by
  unfold runScriptPermits
  revert same
  generalize runScriptStep context firstClock firstIndex firstConnection first firstParameters =
    firstStep
  generalize runScriptStep context secondClock secondIndex secondConnection second
    secondParameters = secondStep
  intro same
  split <;> split <;> simp only [RunStep.output] at same <;> (try subst same) <;> simp_all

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

/-- The output of a resolved statement at a zero-based index on the connection with the values
bound to its parameters, as {name}`runScriptStep` gives it: {name}`clockUnmodeled` for a statement
that reads a clock that the run does not have, {name}`counterUnknownReason` for an unknown counter,
{name}`unmodeledHere` for a statement that fails the support check, and otherwise
{name}`Output.ofStep` of its run and its transition. The optional {lit}`initial` database is the one that the
sources of the initial origin of a query read; with none, as in {name}`runScriptStep`, such a source gives no rows
and the output is not modeled. -/
def resolvedStepOutput (clock : Option Clock) (index : Nat) (connection : Connection) (parameters : List Value)
    (resolved : Resolved.Statement) (initial : Option Database := none) : Output :=
  match statementClock clock index resolved with
  | none => .unmodeled clockUnmodeled
  | some value => match connection.state.counters.firstUnknown resolved.counterReads with
    | some kind => .unmodeled (counterUnknownReason kind)
    | none =>
      let run := connection.state.statementRun value parameters resolved initial
      if !run.ready then .unmodeled unmodeledHere
      else Output.ofStep value parameters resolved connection.state run (advanceRun index resolved connection.state run) initial

/-- Compute a statement's output using the given state for name resolution and the supplied
connection for execution. This allows a known catalog to determine the statement while the
database rows and counters of the actual connection are still variables. -/
def statementOutputAt (context : ResolveContext) (schema : ResolveState) (statement : Syntax.Statement)
    (clock : Option Clock) (index : Nat) (connection : Connection) (parameters : List Value) : Output :=
  match resolveStatement context schema statement with
  | .error restriction => .unmodeled restriction.reason
  | .ok (resolved, _) => resolvedStepOutput clock index connection parameters resolved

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

end Belay.Sqlite.Model
