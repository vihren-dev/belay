module

public import Belay.Sqlite.Model.Execution.Claims.RunHoldsLaws
public import Belay.Sqlite.Model.Execution.Dispatch.ConnectionStep
public import Belay.Sqlite.Model.Execution.Dispatch.OutputSemantics
public import Belay.Sqlite.Model.Execution.Dispatch.ScriptExecution
public import Belay.Sqlite.Model.Execution.Dispatch.ScriptRun
public import Belay.Sqlite.Model.Execution.Dispatch.StepSemantics
public import Belay.Sqlite.Model.Execution.State.Output
public import Belay.Sqlite.Model.Execution.State.ScriptRunAllLaws
public import Belay.Sqlite.Model.Query.Exec
import Belay.Sqlite.Model.Resolution.Write.SingleStatementLaws
import all Belay.Sqlite.Model.Execution.Claims.RunHoldsLaws
import all Belay.Sqlite.Model.Execution.Dispatch.ConnectionStep
import all Belay.Sqlite.Model.Execution.Dispatch.InsertSelectAlternativesLaws
import all Belay.Sqlite.Model.Execution.Dispatch.OutputSemantics
import all Belay.Sqlite.Model.Execution.Dispatch.ScriptExecution
import all Belay.Sqlite.Model.Execution.Dispatch.ScriptRun
import all Belay.Sqlite.Model.Execution.Dispatch.StatementReadinessLaws
import all Belay.Sqlite.Model.Execution.Dispatch.StepSemantics
import all Belay.Sqlite.Model.Execution.State.Connection
import all Belay.Sqlite.Model.Execution.State.Output
import all Belay.Sqlite.Model.Execution.State.ScriptRunAllLaws
import all Belay.Sqlite.Model.Execution.State.SqlState
import all Belay.Sqlite.Model.Execution.State.StatementExecutionLaws

public section

set_option doc.verso true

/-! The step of a statement that continues (ADR 0019, D4, amended 2026-10-25): what a step that continues says
about its statement, its output, its next connection and its further executions. The consequences for the executions
of a whole script are in {lit}`Belay.Sqlite.Model.ScriptRunSingleton`. -/

namespace Belay.Sqlite.Model

/-- What a step that continues says about its statement, for every context, optional clock, index,
connection, statement, values, output, connection and list of further executions: if
{name}`runScriptStep` continues with them, then

* the statement resolves against the connection to a resolved statement and a resolution state, its
  clock value exists, the connection knows each counter that it reads, and its run passes the support
  check ({name}`StatementRun.ready`);
* the output is the output of its run and its transition ({name}`Output.ofStep`), which does not end the
  run, and the next connection is {name}`Connection.afterStep` of that transition with the counts of the
  run;
* the further executions are those of the alternatives of the run
  ({name}`StatementExecution.ofAlternatives`).

Proof sketch: unfold the step along its cases; a restriction, a missing clock value, an unknown counter,
a failed support check and an output {name}`Output.unmodeled` end the run, and an alternative without
an output ends it too. -/
theorem runScriptStep_continued_spec {context : ResolveContext} {clock : Option Clock} {index : Nat}
    {connection : Connection} {statement : Syntax.Statement} {parameters : List Value} {output : Output}
    {next : Connection} {others : List StatementExecution}
    (step : runScriptStep context clock index connection statement parameters = .continued output next others) :
    ∃ resolved after value,
      resolveStatement context connection.resolveState statement = .ok (resolved, after) ∧
      statementClock clock index resolved = some value ∧
      connection.state.counters.firstUnknown resolved.counterReads = none ∧
      (connection.state.statementRun value parameters resolved).ready = true ∧
      Output.ofStep value parameters resolved connection.state (connection.state.statementRun value parameters resolved)
        (advanceRun index resolved connection.state (connection.state.statementRun value parameters resolved)) = output ∧
      output.endsRun = false ∧
      next = connection.afterStep after (connection.state.statementRun value parameters resolved).counts
        (advanceRun index resolved connection.state (connection.state.statementRun value parameters resolved)) ∧
      ∃ further, StatementExecution.ofAlternatives index parameters connection resolved after value
          (connection.state.statementRun value parameters resolved) = .ok further ∧
        others = further.map StatementExecution.Traced.execution := by
  unfold runScriptStep runScriptStepWith at step
  cases resolution : resolveStatement context connection.resolveState statement with
  | error restriction => simp [resolution] at step
  | ok pair =>
    obtain ⟨resolved, after⟩ := pair
    simp only [resolution] at step
    cases valued : statementClock clock index resolved with
    | none => simp [valued] at step
    | some value =>
      simp only [valued] at step
      cases unknown : connection.state.counters.firstUnknown resolved.counterReads with
      | some kind => simp [unknown] at step
      | none =>
        simp only [unknown] at step
        by_cases ready : (connection.state.statementRun value parameters resolved).ready = true
        · simp only [ready, Bool.not_true, Bool.false_eq_true, ite_false] at step
          unfold ranScriptStep at step
          generalize ofStep : Output.ofStep value parameters resolved connection.state
            (connection.state.statementRun value parameters resolved)
            (advanceRun index resolved connection.state (connection.state.statementRun value parameters resolved)) = produced at step
          cases traced : StatementExecution.ofAlternatives index parameters connection resolved after value
              (connection.state.statementRun value parameters resolved) with
          | error reason => cases produced <;> simp [RunStep.withOthers, traced, Except.map] at step
          | ok further =>
            cases produced <;> simp [RunStep.withOthers, traced, Except.map] at step <;>
              (obtain ⟨rfl, rfl, rfl⟩ := step
               exact ⟨_, _, _, by first | rfl | exact resolution, by first | rfl | exact valued,
                 by first | rfl | exact unknown, ready, ofStep, rfl, rfl, further, traced, rfl⟩)
        · simp [ready] at step

/-- For every index, values, connection, resolved statement, resolution state, clock value, run,
transition, output, connection and list of further executions: if the step of a statement that ran
({name}`ranScriptStep`) continues with them, the further executions are the executions of the
alternatives of the run ({name}`StatementExecution.ofAlternatives`). So a user that needs the run and
transition of a further execution reads them there. Proof sketch: unfold the step; an output
{name}`Output.unmodeled` ends the run, and otherwise the step lists the executions of the
alternatives, and ends the run when one has no output. -/
theorem ranScriptStep_continued {index : Nat} {parameters : List Value} {connection : Connection}
    {resolved : Resolved.Statement} {after : ResolveState} {value : Int} {run : StatementRun}
    {transition : SqlTransition} {output : Output} {next : Connection} {others : List StatementExecution}
    (step : ranScriptStep index parameters connection resolved after value run transition =
      .continued output next others) :
    ∃ further, StatementExecution.ofAlternatives index parameters connection resolved after value run = .ok further ∧
      others = further.map StatementExecution.Traced.execution := by
  unfold ranScriptStep at step
  split at step
  · cases step
  all_goals
    cases traced : StatementExecution.ofAlternatives index parameters connection resolved after value run with
    | error reason => simp [traced, RunStep.withOthers, Except.map] at step
    | ok further =>
      simp only [traced, Except.map, RunStep.withOthers] at step
      injection step with _ _ same
      exact ⟨further, rfl, same.symm⟩

/-- For every context, optional clock, index, connection, statement, values, output, connection, list of
further executions, resolved statement and resolution state: if the step of the statement continues and the
statement resolves to a statement that is no INSERT from a query without rules
({name}`Resolved.Statement.fromQuery`), the step has no further execution. So such a statement has one
next state. Proof sketch: {name}`runScriptStep_continued_spec` gives the further executions as those of the
alternatives of the run, and the run has none ({name}`SqlState.statementRun_alternatives`). -/
theorem runScriptStep_others {context : ResolveContext} {clock : Option Clock} {index : Nat}
    {connection : Connection} {statement : Syntax.Statement} {parameters : List Value} {output : Output}
    {next : Connection} {others : List StatementExecution} {resolved : Resolved.Statement} {after : ResolveState}
    (step : runScriptStep context clock index connection statement parameters = .continued output next others)
    (resolution : resolveStatement context connection.resolveState statement = .ok (resolved, after))
    (single : resolved.fromQuery = false) : others = [] := by
  obtain ⟨resolved', after', value, found, _, _, _, _, _, _, further, listed, same⟩ := runScriptStep_continued_spec step
  rw [resolution] at found
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj found).symm
  rw [StatementExecution.ofAlternatives_of_single index parameters connection resolved' after' value
    (SqlState.statementRun_alternatives _ _ _ _ _ single)] at listed
  cases listed
  simpa using same

/-- For every step of a statement that continues, and every execution of the step
({name}`RunStep.executions`): the statement resolves, its clock is the value selected by {name}`statementClock`, its run passes the support check, and the next
connection of the execution is the connection after the transition of some run
({name}`Connection.afterStep`, {name}`advanceRun`), whose effect is the effect of an admitted execution of
the statement ({name}`StatementRun.effects`). So a law about the effect of every admitted execution of a
statement is a law about the next connection of every execution of its step. Proof sketch: the model's own
execution is the run of the statement ({name}`runScriptStep_continued_spec`); a further execution comes from an
alternative of the run ({name}`StatementExecution.ofAlternatives_mem`), whose run has the effect of the
alternative. -/
theorem runScriptStep_execution_runs {context : ResolveContext} {clock : Option Clock} {index : Nat}
    {connection : Connection} {statement : Syntax.Statement} {parameters : List Value} {output : Output}
    {next : Connection} {others : List StatementExecution}
    (step : runScriptStep context clock index connection statement parameters = .continued output next others) :
    ∃ resolved after value,
      resolveStatement context connection.resolveState statement = .ok (resolved, after) ∧
      statementClock clock index resolved = some value ∧
      (connection.state.statementRun value parameters resolved).ready = true ∧
      ∀ execution ∈ (RunStep.continued output next others).executions,
        ∃ run : StatementRun, run.effect ∈ (connection.state.statementRun value parameters resolved).effects ∧
          execution.next = connection.afterStep after run.counts (advanceRun index resolved connection.state run) := by
  obtain ⟨resolved, after, value, found, selected, _, ready, _, _, nextEq, further, listed, rfl⟩ := runScriptStep_continued_spec step
  refine ⟨resolved, after, value, found, selected, ready, ?_⟩
  intro execution member
  simp only [RunStep.executions, List.mem_cons, List.mem_map] at member
  rcases member with rfl | ⟨traced, inFurther, rfl⟩
  · exact ⟨_, StatementRun.effect_mem_effects _, nextEq⟩
  · obtain ⟨alternative, inAlternatives, _, transitionEq, nextAlternative, -⟩ :=
      StatementExecution.ofAlternatives_mem listed traced inFurther
    exact ⟨alternative.toRun, List.mem_cons_of_mem _ (List.mem_map_of_mem inAlternatives),
      by rw [nextAlternative, transitionEq]; rfl⟩

/-! The executions of the steps of a script (ADR 0019, D4, amended 2026-10-25), from the step theorems of
{lit}`ScriptRunContinued`. Every statement that
the model describes has one execution, except INSERT from a query without rules
({lit}`Resolved.Statement.fromQuery`), which can have several. For a script whose statements all have
one execution, the complete executions of the script are its one traversal ({lit}`runScriptAllFrom_eq`).
A law that must hold for every statement quantifies over all executions of each step instead
({lit}`runScriptStep_execution_runs`). -/

/-- For every step of a statement that continues: none of its executions has an output that ends the run
({name}`Output.endsRun`). So every execution of a step leaves a modeled output, which a later statement
continues from. Proof sketch: the model's own output continues the run ({name}`runScriptStep_continued_spec`),
and so does the output of each further execution ({name}`StatementExecution.ofAlternatives_continues`). -/
theorem runScriptStep_executions_continue {context : ResolveContext} {clock : Option Clock} {index : Nat}
    {connection : Connection} {statement : Syntax.Statement} {parameters : List Value} {output : Output}
    {next : Connection} {others : List StatementExecution}
    (step : runScriptStep context clock index connection statement parameters = .continued output next others) :
    ∀ execution ∈ (RunStep.continued output next others).executions, execution.output.endsRun = false := by
  obtain ⟨resolved, after, value, _, _, _, _, _, endsRun, _, further, listed, rfl⟩ :=
    runScriptStep_continued_spec step
  intro execution member
  simp only [RunStep.executions, List.mem_cons, List.mem_map] at member
  rcases member with rfl | ⟨traced, inFurther, rfl⟩
  · exact endsRun
  · exact StatementExecution.ofAlternatives_continues listed traced inFurther

/-- For every context, optional clock, index, connection and statements with their values, when each
statement that the run reaches resolves to a statement that is no INSERT from a query without rules
({name}`ScriptConditionsWith` for the condition {lit}`fromQuery = false`), the complete executions of the
script ({name}`runScriptAllFrom`) are the one run of the model's traversal ({name}`runScriptFrom`). So every
law about that run holds for every complete execution of the script. Proof sketch: induction on the
statements; the step has no further execution ({name}`runScriptStep_others`), so the executions of the rest
start from its one connection. -/
theorem runScriptAllFrom_eq (context : ResolveContext) (clock : Option Clock) :
    ∀ (index : Nat) (connection : Connection) (script : List (Syntax.Statement × List Value)),
      ScriptConditionsWith (fun _ => True) (fun _ _ _ resolved _ => resolved.fromQuery = false) context clock index connection script →
        runScriptAllFrom context clock index connection script = [runScriptFrom context clock index connection script]
  | _, _, [], _ => by simp [runScriptFrom, runScriptAllFrom, runScriptAllWith]
  | index, connection, (statement, parameters) :: rest, single => by
    unfold runScriptFrom runScriptAllFrom
    cases step : runScriptStep context clock index connection statement parameters with
    | ended reason => simp [runScriptAllWith, step]
    | continued output next others =>
      simp only [ScriptConditionsWith, step] at single
      obtain ⟨found, later⟩ := single
      obtain ⟨resolved, after, value, resolution, selected, ready, _⟩ := runScriptStep_execution_runs step
      obtain rfl := runScriptStep_others step resolution (found ⟨trivial, fun _ _ => trivial⟩ resolved after value resolution selected ready)
      have := runScriptAllFrom_eq context clock (index + 1) next rest (later { output, next } (by simp [RunStep.executions]))
      simp only [runScriptAllFrom] at this
      simp [runScriptAllWith, step, RunStep.executions, this]

/-- For every condition that statements are no INSERT from a query without rules
({name}`ScriptConditionsWith` for {lit}`fromQuery = false`), and every step of its first statement that
continues: the step has no further execution, and the condition holds for the rest from the next index
and the next connection. Proof sketch: the first statement resolves to a statement that is no INSERT from
a query ({name}`runScriptStep_execution_runs`), so {name}`runScriptStep_others` applies; the condition of the
rest is asked for the one execution. -/
theorem ScriptConditionsWith.single_step {context : ResolveContext} {clock : Option Clock} {index : Nat}
    {connection : Connection} {statement : Syntax.Statement} {parameters : List Value}
    {rest : List (Syntax.Statement × List Value)} {output : Output} {next : Connection}
    {others : List StatementExecution}
    (single : ScriptConditionsWith (fun _ => True) (fun _ _ _ resolved _ => resolved.fromQuery = false) context clock index connection
      ((statement, parameters) :: rest))
    (step : runScriptStep context clock index connection statement parameters = .continued output next others) :
    others = [] ∧ ScriptConditionsWith (fun _ => True) (fun _ _ _ resolved _ => resolved.fromQuery = false) context clock (index + 1) next rest := by
  simp only [ScriptConditionsWith, step] at single
  obtain ⟨found, later⟩ := single
  obtain ⟨resolved, after, value, resolution, selected, ready, _⟩ := runScriptStep_execution_runs step
  obtain rfl := runScriptStep_others step resolution (found ⟨trivial, fun _ _ => trivial⟩ resolved after value resolution selected ready)
  exact ⟨rfl, later { output, next } (by simp [RunStep.executions])⟩

/-! The error of a statement whose output in a run ({name}`Belay.Sqlite.Model.runScriptStep`) is
{name}`Belay.Sqlite.Model.Output.error`, so that a diagnostic can give its message. The output
keeps only the result code; {lit}`runScriptStepFailure` gives the error, and
two theorems tie it to the output in both directions. -/

/-- The error of a statement that fails with the values bound to its parameters on the
connection, with an optional clock, with the statement as it resolves. It takes the same steps
as {name}`runScriptStep`: it resolves the statement, takes its clock value
({name}`statementClock`), runs the statement with the values at that value
({name}`SqlState.statementRun`) and advances with {name}`advanceRun`, and gives the error with which
the transition stops ({name}`haltError`). It is
{lean}`(none : Option (Resolved.Statement × ExecutionError))` for a statement that has a
restriction, reads the clock in a run without a clock, reads a counter that the connection does
not know, fails the support check or does not
stop with an error. A diagnostic uses it to tell which error the output {name}`Output.error`
of the run has. -/
def runScriptStepFailure (context : ResolveContext) (clock : Option Clock) (index : Nat) (connection : Connection)
    (statement : Syntax.Statement) (parameters : List Value) : Option (Resolved.Statement × ExecutionError) :=
  match resolveStatement context connection.resolveState statement with
  | .error _ => none
  | .ok (resolved, _) =>
    match statementClock clock index resolved with
    | none => none
    | some value => match connection.state.counters.firstUnknown resolved.counterReads with
      | some _ => none
      | none =>
        let run := connection.state.statementRun value parameters resolved
        if !run.ready then none
        else (haltError (advanceRun index resolved connection.state run)).map ((resolved, ·))

/-- For every list of results and code, {name}`Output.ofResults` of the results is not
{name}`Output.error` of the code. Proof sketch: each case of the sort gives
{name}`Output.rows`, {name}`Output.unmodeled` or {name}`Output.oneOf`. -/
theorem Output.ofResults_ne_error (results : List (Bags.Ranked (List Value))) (code : Nat) :
    Output.ofResults results ≠ .error code := by
  unfold Output.ofResults
  split <;> simp

/-- For every clock, list of values, statement, state, run and transition: if {name}`Output.ofStep`
gives
{name}`Output.error` with a code, then the transition stops with an error
({name}`haltError`) whose {name}`ExecutionError.primaryCode` is that code. Proof sketch: split
each match of {name}`Output.ofStep`; only the case of an error that is not
{name}`ExecutionError.unmodeled` gives {name}`Output.error`, and a query's output is not one
({name}`Output.ofResults_ne_error`). -/
theorem Output.ofStep_error {clock : Int} {parameters : List Value} {statement : Resolved.Statement}
    {before : SqlState} {run : StatementRun} {transition : SqlTransition} {code : Nat}
    (output : Output.ofStep clock parameters statement before run transition = .error code) :
    ∃ failure, haltError transition = some failure ∧ failure.primaryCode = code := by
  unfold Output.ofStep at output
  split at output <;> (repeat' split at output) <;> simp_all [Output.ofResults_ne_error, Output.bag]

/-- For every context, optional clock, index, connection, statement, list of values, code and
connection {lit}`next`: if {name}`runScriptStep` with the clock and the values gives the output {name}`Output.error`
with the code and continues with {lit}`next`, then {name}`runScriptStepFailure` with the clock and
the values gives some resolved statement and error, and the
error's {name}`ExecutionError.primaryCode` is that code. So the error that a diagnostic names is
the one of the run's output. Proof sketch: both functions take the same steps; the output is
{name}`Output.error` only for a transition that stops with an error of that code
({name}`Output.ofStep_error`). -/
theorem runScriptStep_error_failure {context : ResolveContext} {clock : Option Clock} {index : Nat}
    {connection next : Connection} {statement : Syntax.Statement} {parameters : List Value} {code : Nat}
    {others : List StatementExecution}
    (step : runScriptStep context clock index connection statement parameters = .continued (.error code) next others) :
    ∃ resolved failure, runScriptStepFailure context clock index connection statement parameters =
      some (resolved, failure) ∧ failure.primaryCode = code := by
  obtain ⟨resolved, after, value, resolution, valued, unknown, ready, ofStep, _, _, _⟩ := runScriptStep_continued_spec step
  obtain ⟨failure, halted, primary⟩ := Output.ofStep_error ofStep
  refine ⟨resolved, failure, ?_, primary⟩
  unfold runScriptStepFailure
  simp [resolution, valued, unknown, ready, halted]

/-! Scripts without INSERT from a query (ADR 0019, D4, amended 2026-10-25). A script whose statements are
none of them written as INSERT from a query meets the condition of {name}`Belay.Sqlite.Model.ScriptConditionsWith` that no
statement it reaches is an INSERT from a query, on every connection. So its statements have one execution
each, and the laws that read the model's own run hold for every complete execution. -/

/-- For every context, optional clock, index, connection and statements with their values, none of which is
written as INSERT from a query ({name}`Syntax.Statement.isInsertSelect`): no statement that the run reaches
resolves to an INSERT from a query without rules. Plain words: a script that has no INSERT from a query has one
execution for each statement, on every connection. Proof sketch: induction on the statements; the head
resolves to such a statement by {name}`resolveStatement_single`, and the rest meets the condition on every
connection by the induction hypothesis. -/
theorem ScriptConditionsWith.of_not_insertSelect (context : ResolveContext) (clock : Option Clock) :
    ∀ (index : Nat) (connection : Connection) (script : List (Syntax.Statement × List Value)),
      (∀ entry ∈ script, entry.1.isInsertSelect = false) →
        ScriptConditionsWith (fun _ => True) (fun _ _ _ resolved _ => resolved.fromQuery = false) context clock index connection script
  | _, _, [], _ => trivial
  | index, connection, (statement, parameters) :: rest, notQuery => by
    refine ⟨fun _ resolved after _ found _ _ =>
      resolveStatement_single context connection.resolveState after statement resolved
        (notQuery _ (List.mem_cons_self ..)) found, ?_⟩
    cases step : runScriptStep context clock index connection statement parameters with
    | ended reason => trivial
    | continued output next others =>
      intro execution _
      exact ScriptConditionsWith.of_not_insertSelect context clock (index + 1) execution.next rest
        fun entry member => notQuery entry (List.mem_cons_of_mem _ member)

end Belay.Sqlite.Model
