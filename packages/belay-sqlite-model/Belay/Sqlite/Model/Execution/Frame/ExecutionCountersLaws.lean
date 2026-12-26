module

public import Belay.Sqlite.Model.Execution.Dispatch.ConnectionStep
public import Belay.Sqlite.Model.Execution.Dispatch.OutputSemantics
public import Belay.Sqlite.Model.Execution.Dispatch.ScriptExecution
public import Belay.Sqlite.Model.Execution.Dispatch.ScriptRun
public import Belay.Sqlite.Model.Execution.Dispatch.StepSemantics
public import Belay.Sqlite.Model.Execution.State.Connection
public import Belay.Sqlite.Model.Execution.State.SqlState
public import Belay.Sqlite.Model.Query.Exec
import Belay.Sqlite.Model.Values.Core.ValueLaws
import all Belay.Sqlite.Model.Execution.Dispatch.ConnectionStep
import all Belay.Sqlite.Model.Execution.Dispatch.OutputSemantics
import all Belay.Sqlite.Model.Execution.Dispatch.ScriptExecution
import all Belay.Sqlite.Model.Execution.Dispatch.ScriptRun
import all Belay.Sqlite.Model.Execution.Dispatch.ScriptRunAppendLaws
import all Belay.Sqlite.Model.Execution.Dispatch.StepSemantics
import all Belay.Sqlite.Model.Execution.State.Connection
import all Belay.Sqlite.Model.Execution.State.Output
import all Belay.Sqlite.Model.Execution.State.ScriptRunAllLaws
import all Belay.Sqlite.Model.Execution.State.SqlState

public section

set_option doc.verso true

/-! A statement does not depend on the counters of its connection that it does not read
(ADR 0024, D1 and D2). A state that knows fewer counters takes the same transition as one that
knows more, and its output is the same, unless the statement reads a counter that the first state
does not know. The statement result supplies the step fact for the whole-run result. -/

namespace Belay.Sqlite.Model

/-- The first state is the second state with fewer known counters: the same database, snapshot
and clock assignment, and each counter that the first state knows has the same value in the
second ({name}`Counters.LessKnown`). For example, the idle state of a database with unknown counters
is below the same state with known counters. -/
def SqlState.LessKnown (first second : SqlState) : Prop :=
  first.database = second.database ∧ first.snapshot = second.snapshot ∧ first.clock = second.clock ∧
    first.counters.LessKnown second.counters

/-- Two transitions where the first knows fewer counters: both continue with states where the first
state knows fewer counters ({name}`SqlState.LessKnown`), or both halt with the same outcome. -/
def SqlTransition.LessKnown : SqlTransition → SqlTransition → Prop
  | .next first, .next second => first.LessKnown second
  | .halt first, .halt second => first = second
  | .next _, .halt _ | .halt _, .next _ => False

/-- The first connection is the second connection with fewer known counters: its state is below
the state of the second ({name}`SqlState.LessKnown`) and it has the same settings. For example, a
connection and the same connection after a write are not in this relation when the write
changed the database. -/
def Connection.LessKnown (first second : Connection) : Prop :=
  first.state.LessKnown second.state ∧ first.foreignKeys = second.foreignKeys ∧
    first.recursiveTriggers = second.recursiveTriggers

/-- For every statement and effect, and two states where the first knows fewer counters: the
transitions of {name}`advanceWith` for the effect are in the same relation
({name}`SqlTransition.LessKnown`). Proof sketch: no case reads the counters; split on the
statement and the snapshot. -/
theorem advanceWith_counters (position : Nat) (statement : Resolved.Statement) (effect : Effect) {first second : SqlState}
    (same : first.LessKnown second) :
    (advanceWith position statement first effect).LessKnown (advanceWith position statement second effect) := by
  obtain ⟨database, snapshot, clockOf, counters⟩ := same
  cases first
  cases second
  simp only at database snapshot clockOf counters
  subst database snapshot clockOf
  cases statement <;>
    first
    | (cases effect with
        | ok database =>
          simp [advanceWith, SqlState.publish, SqlTransition.LessKnown, SqlState.LessKnown, counters]
        | error failure =>
          obtain ⟨reason, reached⟩ := failure
          simp [advanceWith, SqlState.publish, SqlState.failed, SqlState.finish, SqlTransition.LessKnown])
    | (simp only [advanceWith]
       split <;> simp [SqlState.finish, SqlTransition.LessKnown, SqlState.LessKnown, counters])

/-- For every transition pair in the relation {name}`SqlTransition.LessKnown` and every counts: the
transitions after the counts ({name}`SqlTransition.counted`) are in the relation. Proof sketch: a
halt stays, and the counts change only the counters of a state, in the same way for both
({name}`Counters.LessKnown.apply`). -/
theorem SqlTransition.counted_counters (counts : Counts) {first second : SqlTransition}
    (same : first.LessKnown second) : (first.counted counts).LessKnown (second.counted counts) := by
  cases first <;> cases second
  · obtain ⟨database, snapshot, clockOf, counters⟩ := same
    exact ⟨database, snapshot, clockOf, counters.apply counts⟩
  · exact absurd same id
  · exact absurd same id
  · simp only [SqlTransition.LessKnown] at same
    simp [SqlTransition.counted, SqlTransition.LessKnown, same]

/-- For every position, statement and run, and two states where the first knows fewer counters: the
transitions of {name}`advanceRun` are in the relation {name}`SqlTransition.LessKnown`. Proof
sketch: {name}`advanceWith_counters` and {name}`SqlTransition.counted_counters`. -/
theorem advanceRun_counters (position : Nat) (statement : Resolved.Statement) (run : StatementRun)
    {first second : SqlState} (same : first.LessKnown second) :
    (advanceRun position statement first run).LessKnown (advanceRun position statement second run) :=
  SqlTransition.counted_counters run.counts (advanceWith_counters position statement run.effect same)

/-- For every value of the clock, statement, values and run, and two states where the first knows
fewer counters, and every statement whose counters the first state knows: the run of the statement
on the second state is its run on the first ({name}`SqlState.statementRun`). Proof sketch: the
database is the same, and the views of the counters that the statement reads are the same
({name}`Counters.LessKnown.view_eq`), so the statement sees the same values. -/
theorem SqlState.statementRun_counters {first second : SqlState} (same : first.LessKnown second)
    (value : Int) (parameters : List Value) (statement : Resolved.Statement)
    (known : first.counters.firstUnknown statement.counterReads = none) :
    second.statementRun value parameters statement = first.statementRun value parameters statement := by
  obtain ⟨database, _, _, counters⟩ := same
  obtain ⟨view, secondKnown⟩ := counters.view_eq known
  unfold SqlState.statementRun
  rw [database, view, secondKnown, known]

/-- For every clock value, values, statement and run, two states where the first knows fewer
counters and the first state knows every counter that the statement reads, and two transitions in
the relation {name}`SqlTransition.LessKnown`: the outputs of {name}`Output.ofStep` are equal. Proof
sketch: the output reads the states only for their database and for the counters that the statement
reads, which are the same ({name}`Counters.LessKnown.view_eq`), and the transitions only for whether
they continue or how they halt. -/
theorem Output.ofStep_counters (clock : Int) (parameters : List Value) (statement : Resolved.Statement)
    (run : StatementRun) {first second : SqlState} {firstStep secondStep : SqlTransition}
    (same : first.LessKnown second) (known : first.counters.firstUnknown statement.counterReads = none)
    (steps : firstStep.LessKnown secondStep) :
    Output.ofStep clock parameters statement first run firstStep =
      Output.ofStep clock parameters statement second run secondStep := by
  obtain ⟨database, snapshot, clockOf, counters⟩ := same
  obtain ⟨view, _⟩ := counters.view_eq known
  cases first
  cases second
  simp only at database snapshot clockOf view
  subst database snapshot clockOf
  simp only [Output.ofStep, statementOutput, possibleOutput, view]
  cases firstStep <;> cases secondStep
  · cases statement <;> rfl
  · exact absurd steps id
  · exact absurd steps id
  · simp only [SqlTransition.LessKnown] at steps
    subst steps
    rfl

/-! Executions on a connection that knows fewer counters (ADR 0017, S6; ADR 0019, D4). A statement
that does not read an unknown counter gives the same executions on a connection that knows fewer
counters: the same outputs, and next connections where the first knows fewer counters. This holds
for the execution of the model's own run and for the further executions of the alternatives of the
run. -/

/-- The relation between an execution on a connection that knows fewer counters and an execution on
one that knows more: the same output, and next connections where the first knows fewer counters
({name}`Connection.LessKnown`). -/
def StatementExecution.LessKnown (first second : StatementExecution) : Prop :=
  first.output = second.output ∧ first.next.LessKnown second.next

/-- The relation {name}`StatementExecution.LessKnown` between two lists of executions, position by
position. Two lists of different length are not in the relation. -/
def StatementExecution.LessKnownAll : List StatementExecution → List StatementExecution → Prop
  | [], [] => True
  | [], _ :: _ | _ :: _, [] => False
  | first :: firsts, second :: seconds => first.LessKnown second ∧ StatementExecution.LessKnownAll firsts seconds

/-- For every connection pair in the relation {name}`Connection.LessKnown`, every after-state,
counts and transition pair in the relation {name}`SqlTransition.LessKnown`: the connections after
the step are in the relation. Proof sketch: a transition that continues gives its state; a halt
gives the database of its outcome, which is the same on both sides, and the counters after the
counts ({name}`Counters.LessKnown.apply`). -/
theorem Connection.afterStep_counters {first second : Connection} (after : ResolveState) (counts : Counts)
    {firstStep secondStep : SqlTransition} (same : first.LessKnown second)
    (steps : firstStep.LessKnown secondStep) :
    (first.afterStep after counts firstStep).LessKnown (second.afterStep after counts secondStep) := by
  obtain ⟨⟨database, snapshot, clockOf, counters⟩, _, _⟩ := same
  cases firstStep <;> cases secondStep
  · exact ⟨steps, rfl, rfl⟩
  · exact absurd steps id
  · exact absurd steps id
  · simp only [SqlTransition.LessKnown] at steps
    subst steps
    rename_i outcome
    cases outcome <;>
      exact ⟨⟨rfl, rfl, clockOf, counters.apply counts⟩, rfl, rfl⟩

/-- The relation between the results of {name}`StatementExecution.ofRun` on two connections: both
give an execution and the executions are in the relation {name}`StatementExecution.LessKnown`, or
both fail with the same reason. -/
def StatementExecution.OfRunLessKnown : Except String StatementExecution → Except String StatementExecution → Prop
  | .ok first, .ok second => first.LessKnown second
  | .error first, .error second => first = second
  | .ok _, .error _ | .error _, .ok _ => False

/-- For every values, statement, resolution state, clock value and run, two connections where the
first knows fewer counters and knows every counter that the statement reads, and two transitions in
the relation {name}`SqlTransition.LessKnown`: the results of {name}`StatementExecution.ofRun` are in
the relation {name}`StatementExecution.OfRunLessKnown`. Proof sketch: the outputs are equal
({name}`Output.ofStep_counters`), so both fail with one reason or both give one output, and then
{name}`Connection.afterStep_counters` relates the next connections. -/
theorem StatementExecution.ofRun_counters (parameters : List Value) {first second : Connection}
    (same : first.LessKnown second) (resolved : Resolved.Statement) (after : ResolveState) (value : Int)
    (run : StatementRun) {firstStep secondStep : SqlTransition}
    (known : first.state.counters.firstUnknown resolved.counterReads = none)
    (steps : firstStep.LessKnown secondStep) :
    StatementExecution.OfRunLessKnown (StatementExecution.ofRun parameters first resolved after value run firstStep)
      (StatementExecution.ofRun parameters second resolved after value run secondStep) := by
  unfold StatementExecution.ofRun
  rw [Output.ofStep_counters value parameters resolved run same.1 known steps]
  generalize Output.ofStep value parameters resolved second.state run secondStep = output
  cases output
  all_goals first
    | exact rfl
    | exact ⟨rfl, Connection.afterStep_counters after run.counts same steps⟩

/-- The relation between the further executions of a run on two connections: both give a list of
executions that are in the relation {name}`StatementExecution.LessKnownAll`, or both fail with the
same reason. -/
def StatementExecution.AlternativesLessKnown :
    Except String (List StatementExecution.Traced) → Except String (List StatementExecution.Traced) → Prop
  | .ok first, .ok second =>
    StatementExecution.LessKnownAll (first.map StatementExecution.Traced.execution)
      (second.map StatementExecution.Traced.execution)
  | .error first, .error second => first = second
  | .ok _, .error _ | .error _, .ok _ => False

/-- For every two results of {name}`StatementExecution.ofRun` in the relation
{name}`StatementExecution.OfRunLessKnown` and two lists of further executions in the relation
{name}`StatementExecution.AlternativesLessKnown`: the lists with the first result put in front, each
under its own trace, are in the relation. Proof sketch: cases on the results; a failure of either
side is the failure of the whole list. -/
theorem StatementExecution.AlternativesLessKnown.cons {firstHead secondHead : Except String StatementExecution}
    (head : StatementExecution.OfRunLessKnown firstHead secondHead)
    (firstTrace secondTrace : StatementExecution → StatementExecution.Traced)
    (firstOf : ∀ execution, (firstTrace execution).execution = execution)
    (secondOf : ∀ execution, (secondTrace execution).execution = execution)
    {firstTail secondTail : Except String (List StatementExecution.Traced)}
    (tails : StatementExecution.AlternativesLessKnown firstTail secondTail) :
    StatementExecution.AlternativesLessKnown
      (do let head ← Except.map firstTrace firstHead; let tail ← firstTail; pure (head :: tail))
      (do let head ← Except.map secondTrace secondHead; let tail ← secondTail; pure (head :: tail)) := by
  cases firstHead <;> cases secondHead <;> simp only [StatementExecution.OfRunLessKnown] at head
  · subst head
    simp [Except.map, bind, Except.bind, StatementExecution.AlternativesLessKnown]
  · cases firstTail <;> cases secondTail <;>
      simp_all [Except.map, bind, Except.bind, pure, Except.pure, StatementExecution.AlternativesLessKnown,
        StatementExecution.LessKnownAll, StatementExecution.LessKnown]

/-- For every index, values, statement, resolution state, clock value and run, and two connections
where the first knows fewer counters and knows every counter that the statement reads: the further
executions of the run ({name}`StatementExecution.ofAlternatives`) are in the relation
{name}`StatementExecution.AlternativesLessKnown`. Proof sketch: induction on the alternatives, with
{name}`StatementExecution.ofRun_counters` for each, because the transition of each alternative on the
first state is related to its transition on the second ({name}`advanceRun_counters`). -/
theorem StatementExecution.ofAlternatives_counters (index : Nat) (parameters : List Value)
    {first second : Connection} (same : first.LessKnown second) (resolved : Resolved.Statement)
    (after : ResolveState) (value : Int) (run : StatementRun)
    (known : first.state.counters.firstUnknown resolved.counterReads = none) :
    StatementExecution.AlternativesLessKnown
      (StatementExecution.ofAlternatives index parameters first resolved after value run)
      (StatementExecution.ofAlternatives index parameters second resolved after value run) := by
  suffices ∀ alternatives : List StatementRun.Alternative,
      StatementExecution.AlternativesLessKnown
        (StatementExecution.ofAlternatives index parameters first resolved after value
          { run with alternatives := alternatives })
        (StatementExecution.ofAlternatives index parameters second resolved after value
          { run with alternatives := alternatives }) from this run.alternatives
  intro alternatives
  induction alternatives with
  | nil => exact trivial
  | cons alternative rest ih =>
    have head := StatementExecution.ofRun_counters parameters same resolved after value alternative.toRun known
      (advanceRun_counters index resolved alternative.toRun same.1)
    simp only [StatementExecution.ofAlternatives, List.mapM_cons, StatementExecution.traceAlternative] at ih ⊢
    revert head ih
    generalize StatementExecution.ofRun parameters first resolved after value alternative.toRun
      (advanceRun index resolved first.state alternative.toRun) = firstHead
    generalize StatementExecution.ofRun parameters second resolved after value alternative.toRun
      (advanceRun index resolved second.state alternative.toRun) = secondHead
    intro ih head
    exact StatementExecution.AlternativesLessKnown.cons head _ _ (fun _ => rfl) (fun _ => rfl) ih

/-! A run does not depend on the counters of its connection that its statements do not read
(ADR 0024, D1 and D2). A connection that knows fewer counters takes the same steps as one that
knows more, until a statement reads a counter that the first connection does not know: the same
outputs, and next connections that again know fewer counters. A statement that reads such a counter
ends the run with {name}`Belay.Sqlite.Model.counterUnknownReason`, so the law holds for the runs that have no output
with that reason. -/

/-- Whether the output is the end of a run at a statement that calls a counter function whose
counter the connection does not know: {name}`Output.unmodeled` with the reason
{name}`counterUnknownReason` of one of the three counters. -/
def Output.endsAtUnknownCounter (output : Output) : Bool :=
  [CounterKind.changes, .totalChanges, .lastInsertRowid].any fun kind =>
    output == .unmodeled (counterUnknownReason kind)

/-- For every counter, the output that ends a run at a read of it is in the set of
{name}`Output.endsAtUnknownCounter`. Proof sketch: check the three counters. -/
theorem Output.endsAtUnknownCounter_of_reason (kind : CounterKind) :
    (Output.unmodeled (counterUnknownReason kind)).endsAtUnknownCounter = true := by
  cases kind <;> simp [Output.endsAtUnknownCounter]

/-- For every output: if it ends a run at an unknown counter, it ends the run
({name}`Output.endsRun`). So a run with no output that ends it has none that ends at an unknown
counter. Proof sketch: only {name}`Output.unmodeled` ends a run, and the first can be nothing
else. -/
theorem Output.endsRun_of_endsAtUnknownCounter {output : Output} (ends : output.endsAtUnknownCounter = true) :
    output.endsRun = true := by
  cases output <;> simp_all [Output.endsAtUnknownCounter, Output.endsRun]

/-- Whether a step ended the run because a statement reads a counter that the connection does not
know ({name}`counterUnknownReason`). -/
def RunStep.endedUnknown (step : RunStep) : Prop :=
  ∃ kind, step = .ended (counterUnknownReason kind)

/-- What a step of a run gives when the first connection knows fewer counters: either the first
step ends the run because it reads a counter that the first connection does not know, or both
steps are the same. The same steps are two ends with the same reason, and two continuations whose
executions ({name}`RunStep.executions`) are pairwise in the relation
{name}`StatementExecution.LessKnown` ({name}`StatementExecution.LessKnownAll`). -/
def RunStep.LessKnown (first second : RunStep) : Prop :=
  first.endedUnknown ∨ match first, second with
    | .ended firstReason, .ended secondReason => firstReason = secondReason
    | .continued .., .continued .. => StatementExecution.LessKnownAll first.executions second.executions
    | .ended _, .continued .. | .continued .., .ended _ => False

/-- For every counter and step, a first step that ends the run at a read of that counter is in the
relation {name}`RunStep.LessKnown` with the step. Proof sketch: the first disjunct. -/
theorem RunStep.ended_lessKnown (kind : CounterKind) (step : RunStep) :
    (RunStep.ended (counterUnknownReason kind)).LessKnown step :=
  Or.inl ⟨kind, rfl⟩

/-- For every output, two next connections where the first knows fewer counters, and two results of
{name}`StatementExecution.ofAlternatives` in the relation {name}`StatementExecution.AlternativesLessKnown`:
the steps of {name}`ranScriptStep` that continue with them are in the relation
{name}`RunStep.LessKnown`. Proof sketch: cases on the two results; a failure ends both steps with
one reason, and two lists of executions are those of {name}`StatementExecution.LessKnownAll`, with the
execution of the model's own traversal in front. -/
theorem RunStep.withOthers_lessKnown (output : Output) {first second : Connection} (nexts : first.LessKnown second)
    {firstAlternatives secondAlternatives : Except String (List StatementExecution.Traced)}
    (alternatives : StatementExecution.AlternativesLessKnown firstAlternatives secondAlternatives) :
    (RunStep.withOthers output first (firstAlternatives.map (List.map StatementExecution.Traced.execution))).LessKnown
      (RunStep.withOthers output second (secondAlternatives.map (List.map StatementExecution.Traced.execution))) := by
  cases firstAlternatives <;> cases secondAlternatives <;> simp only [StatementExecution.AlternativesLessKnown] at alternatives
  · subst alternatives
    simp [Except.map, RunStep.withOthers, RunStep.LessKnown]
  · simp only [Except.map, RunStep.withOthers, RunStep.LessKnown, RunStep.executions, StatementExecution.LessKnownAll]
    exact Or.inr ⟨⟨rfl, nexts⟩, alternatives⟩

/-- For every context, clock, index, statement and values, and two connections where the first knows
fewer counters: the step of {name}`runScriptStep` on the first connection is in the relation
{name}`RunStep.LessKnown` with the step on the second. So the first step ends at a read of a counter
that the first connection does not know, or both steps end with the same reason, or both give the
same output and again connections in the relation. Proof sketch: resolution, the clock value and the support check read the database, the snapshot and the
settings, which are the same; a first connection that does not end the run knows every counter that
the statement reads, so the run of the statement is the same on both
({name}`SqlState.statementRun_counters`); the output and the next connection follow from
{name}`Output.ofStep_counters`, {name}`advanceRun_counters` and {name}`Connection.afterStep_counters`. -/
theorem runScriptStep_counters (context : ResolveContext) (clock : Option Clock) (index : Nat)
    {first second : Connection} (same : first.LessKnown second) (statement : Syntax.Statement)
    (parameters : List Value) :
    (runScriptStep context clock index first statement parameters).LessKnown
      (runScriptStep context clock index second statement parameters) := by
  have resolving : first.resolveState = second.resolveState := by
    obtain ⟨⟨database, snapshot, _⟩, settings, recursive⟩ := same
    simp only [Connection.resolveState, database, snapshot, settings, recursive]
  unfold runScriptStep runScriptStepWith
  rw [resolving]
  cases resolveStatement context second.resolveState statement with
  | error restriction => simp [RunStep.LessKnown]
  | ok resolvedAfter =>
    obtain ⟨resolved, after⟩ := resolvedAfter
    simp only
    cases statementClock clock index resolved with
    | none => simp [RunStep.LessKnown]
    | some value =>
      cases known : first.state.counters.firstUnknown resolved.counterReads with
      | some kind =>
        simp only
        exact RunStep.ended_lessKnown _ _
      | none =>
        have run := SqlState.statementRun_counters same.1 value parameters resolved known
        have secondKnown := (same.1.2.2.2.view_eq known).2
        simp only [secondKnown, run]
        by_cases ready : (first.state.statementRun value parameters resolved).ready = true
        · have steps := advanceRun_counters index resolved (first.state.statementRun value parameters resolved) same.1
          have output := Output.ofStep_counters value parameters resolved
            (first.state.statementRun value parameters resolved) same.1 known steps
          have alternatives := StatementExecution.ofAlternatives_counters index parameters same resolved after value
            (first.state.statementRun value parameters resolved) known
          simp only [ready, Bool.not_true, Bool.false_eq_true, ite_false, ranScriptStep, output]
          split
          · simp [RunStep.LessKnown]
          all_goals exact RunStep.withOthers_lessKnown _ (Connection.afterStep_counters after _ same steps) alternatives
        · simp [ready, RunStep.LessKnown]

/-- For every context, clock, statements with values, and two connections where the first knows
fewer counters: if no output of the run on the first connection ends at an unknown counter
({name}`Output.endsAtUnknownCounter`), the runs ({name}`runScriptFrom`) have the same
outputs, and end on connections where the first knows fewer counters. So a script that does not
read an unknown counter has the same outputs on a connection that knows no counter as on one that
knows them. Proof sketch: induction on the statements, with {name}`runScriptStep_counters` for
each step; a step that ends the run with another reason ends both runs with it. -/
theorem runScriptFrom_counters (context : ResolveContext) (clock : Option Clock) :
    ∀ (script : List (Syntax.Statement × List Value)) (index : Nat) {first second : Connection},
      first.LessKnown second →
        (∀ output ∈ (runScriptFrom context clock index first script).outputs, output.endsAtUnknownCounter = false) →
        (runScriptFrom context clock index first script).outputs =
            (runScriptFrom context clock index second script).outputs ∧
          (runScriptFrom context clock index first script).connection.LessKnown
            (runScriptFrom context clock index second script).connection
  | [], _, _, _, same, _ => ⟨rfl, same⟩
  | (statement, parameters) :: rest, index, first, second, same, modeled => by
    have step := runScriptStep_counters context clock index same statement parameters
    unfold runScriptFrom at modeled ⊢
    cases firstStep : runScriptStep context clock index first statement parameters with
    | ended reason =>
      rw [firstStep] at step
      simp only [firstStep] at modeled
      rcases step with ⟨kind, known⟩ | sameStep
      · injection known with reasonOf
        have ends := modeled (.unmodeled reason) (by simp)
        rw [reasonOf, Output.endsAtUnknownCounter_of_reason] at ends
        exact absurd ends (by decide)
      · cases secondStep : runScriptStep context clock index second statement parameters with
        | ended other =>
          rw [secondStep] at sameStep
          change reason = other at sameStep
          subst sameStep
          simp only
          exact ⟨trivial, same⟩
        | continued otherOutput otherNext otherOthers => rw [secondStep] at sameStep; exact absurd sameStep id
    | continued output next others =>
      rw [firstStep] at step
      rcases step with ⟨kind, known⟩ | sameStep
      · exact absurd known (by simp)
      · cases secondStep : runScriptStep context clock index second statement parameters with
        | ended other => rw [secondStep] at sameStep; exact absurd sameStep id
        | continued otherOutput otherNext otherOthers =>
          rw [secondStep] at sameStep
          obtain ⟨⟨sameOutput, sameNext⟩, _⟩ := sameStep
          subst sameOutput
          simp only [firstStep] at modeled ⊢
          have later := runScriptFrom_counters context clock rest (index + 1) sameNext
            (fun output found => modeled output (List.mem_cons_of_mem _ found))
          exact ⟨by simp only [later.1], later.2⟩

end Belay.Sqlite.Model
