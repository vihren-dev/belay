module

public import Belay.Sqlite.Model.Execution.Dispatch.ConnectionStep
public import Belay.Sqlite.Model.Execution.Dispatch.OutputSemantics
public import Belay.Sqlite.Model.Execution.Dispatch.ScriptExecution
public import Belay.Sqlite.Model.Execution.State.SqlState
public import Belay.Sqlite.Model.Query.Calm.StatementCalmLaws
public import Belay.Sqlite.Model.Resolution.Exec
import Belay.Sqlite.Model.Values.Core.ValueLaws
import all Belay.Sqlite.Model.Execution.Dispatch.ConnectionStep
import all Belay.Sqlite.Model.Execution.Dispatch.OutputSemantics
import all Belay.Sqlite.Model.Execution.Dispatch.ScriptExecution
import all Belay.Sqlite.Model.Execution.State.Connection
import all Belay.Sqlite.Model.Execution.State.Output
import all Belay.Sqlite.Model.Execution.State.SqlState

public section

set_option doc.verso true

/-! Laws of the executions of a statement (ADR 0019, D4, amended 2026-10-25). They are a module apart
from {lit}`Dispatch.OutputSemantics.lean`, so that the definitions need no proof. -/

namespace Belay.Sqlite.Model

/-- For every index, values, connection, resolved statement, resolution state, clock value and run
without alternatives, the further executions ({name}`StatementExecution.ofAlternatives`) are none.
Proof sketch: the map over no alternatives is the empty list. -/
theorem StatementExecution.ofAlternatives_of_single (index : Nat) (parameters : List Value) (connection : Connection)
    (resolved : Resolved.Statement) (after : ResolveState) (value : Int) {run : StatementRun}
    (single : run.alternatives = []) :
    StatementExecution.ofAlternatives index parameters connection resolved after value run = .ok [] := by
  simp only [StatementExecution.ofAlternatives, single, List.mapM_nil]
  rfl

/-- For every function that can fail, list of arguments and list of results: if the monadic map of
the function over the arguments succeeds with the results, each result is the success of the function
for some argument. Proof sketch: induction on the arguments; the first result is the success for the
first argument, and the rest comes from the map over the other arguments. -/
theorem List.mapM_except_mem {α β : Type} (f : α → Except String β) :
    ∀ (arguments : List α) (results : List β), arguments.mapM f = .ok results →
      ∀ result ∈ results, ∃ argument ∈ arguments, f argument = .ok result
  | [], results, listed => by
    simp only [List.mapM_nil] at listed
    cases listed
    simp
  | argument :: rest, results, listed => by
    simp only [List.mapM_cons] at listed
    cases first : f argument with
    | error reason => simp [first, bind, Except.bind] at listed
    | ok head =>
      cases others : rest.mapM f with
      | error reason => simp [first, others, bind, Except.bind] at listed
      | ok tail =>
        simp only [first, others, bind, Except.bind, pure, Except.pure] at listed
        cases listed
        intro result member
        rcases List.mem_cons.1 member with rfl | member
        · exact ⟨argument, List.mem_cons_self, first⟩
        · obtain ⟨found, inRest, same⟩ := List.mapM_except_mem f rest tail others result member
          exact ⟨found, List.mem_cons_of_mem _ inRest, same⟩

/-- For every index, values, connection, resolved statement, resolution state, clock value, run and
list of further executions: if the executions of the alternatives of the run
({name}`StatementExecution.ofAlternatives`) are the list, each of them comes from an alternative of the
run: its run is the run of the alternative ({name}`StatementRun.Alternative.toRun`), its transition is the
transition of {name}`advanceRun` on the connection, and its next connection is
{name}`Connection.afterStep` of that transition with the counts of the alternative, and its output is the
output of that run and transition ({name}`Output.ofStep`). So a law about the effect of every run of a
statement is a law about every further execution. Proof sketch:
{name}`List.mapM_except_mem` finds the alternative; the execution of an alternative is built from its
run and its transition. -/
theorem StatementExecution.ofAlternatives_mem {index : Nat} {parameters : List Value} {connection : Connection}
    {resolved : Resolved.Statement} {after : ResolveState} {value : Int} {run : StatementRun}
    {further : List StatementExecution.Traced}
    (listed : StatementExecution.ofAlternatives index parameters connection resolved after value run = .ok further) :
    ∀ traced ∈ further, ∃ alternative ∈ run.alternatives,
      traced.run = alternative.toRun ∧ traced.transition = advanceRun index resolved connection.state alternative.toRun ∧
        traced.execution.next = connection.afterStep after alternative.counts traced.transition ∧
        traced.execution.output = Output.ofStep value parameters resolved connection.state alternative.toRun traced.transition := by
  intro traced member
  obtain ⟨alternative, inAlternatives, built⟩ := List.mapM_except_mem _ _ _ listed traced member
  refine ⟨alternative, inAlternatives, ?_⟩
  simp only [StatementExecution.traceAlternative, StatementExecution.ofRun] at built
  cases produced : Output.ofStep value parameters resolved connection.state alternative.toRun
      (advanceRun index resolved connection.state alternative.toRun) with
  | unmodeled reason => simp [produced, Except.map] at built
  | rows rows | done count | error reason | oneOf results | permitted result =>
    all_goals
      simp only [produced, Except.map] at built
      injection built with same
      subst same
      exact ⟨rfl, rfl, rfl, produced.symm⟩

/-- For every index, values, connection, resolved statement, resolution state, clock value, run and
list of further executions: if the executions of the alternatives of the run
({name}`StatementExecution.ofAlternatives`) are the list, no further execution has an output that ends
the run ({name}`Output.endsRun`). Proof sketch: an alternative with the output {name}`Output.unmodeled`
gives no execution ({name}`StatementExecution.ofRun`), and every other output continues the run. -/
theorem StatementExecution.ofAlternatives_continues {index : Nat} {parameters : List Value} {connection : Connection}
    {resolved : Resolved.Statement} {after : ResolveState} {value : Int} {run : StatementRun}
    {further : List StatementExecution.Traced}
    (listed : StatementExecution.ofAlternatives index parameters connection resolved after value run = .ok further) :
    ∀ traced ∈ further, traced.execution.output.endsRun = false := by
  intro traced member
  obtain ⟨alternative, _, built⟩ := List.mapM_except_mem _ _ _ listed traced member
  simp only [StatementExecution.traceAlternative, StatementExecution.ofRun] at built
  cases produced : Output.ofStep value parameters resolved connection.state alternative.toRun
      (advanceRun index resolved connection.state alternative.toRun) with
  | unmodeled reason => simp [produced, Except.map] at built
  | rows rows | done count | error reason | oneOf results | permitted result =>
    all_goals
      simp only [produced, Except.map] at built
      injection built with same
      subst same
      rfl

/-! The chosen execution belongs to the collection of possible statement effects. -/

/-- The effect of a run is one of its effects ({name}`StatementRun.effects`). Proof sketch: it is the
head of the list. -/
theorem StatementRun.effect_mem_effects (run : StatementRun) : run.effect ∈ run.effects :=
  List.mem_cons_self

/-! Calm expressions and statements (ADR 0017, S4): an expression that has no fallible call, reads
no clock and calls no counter function. These syntactic conditions let query-output laws
discharge the corresponding runtime checks without assumptions about a clock or counter values. -/

namespace Resolved

/-- For every calm statement, the statement reads no clock ({name}`Statement.readsClock`). Proof
sketch: a clock read is a part of an expression that reads the clock, which the calm expression
lacks. -/
theorem Statement.Calm.readsClock {statement : Statement} (calm : statement.Calm) : statement.readsClock = false := by
  unfold Statement.readsClock
  simp only [List.any_eq_false]
  exact fun expression member => by simp [calm.quiet.clockFree expression member]

/-- For every calm statement, the statement reads no counter ({name}`Statement.counterReads` is
empty). Proof sketch: a counter that the statement reads is a part of one of its expressions that
calls the counter function, which a calm expression lacks. -/
theorem Statement.Calm.counterReads {statement : Statement} (calm : statement.Calm) : statement.counterReads = [] := by
  exact calm.quiet.counterFree

/-- For every calm statement and every counters, no counter that the statement reads is unknown
({name}`Counters.firstUnknown`), because it reads none. Proof sketch: use the empty list ({name}`Statement.Calm.counterReads`). -/
theorem Statement.Calm.firstUnknown {statement : Statement} (calm : statement.Calm) (counters : Counters) :
    counters.firstUnknown statement.counterReads = none := by
  rw [calm.counterReads, Counters.firstUnknown_nil]

/-! Quiet expressions and statements (ADR 0017, S4): an expression that reads no clock and calls no
counter function, though it may call a function that can fail. A statement whose expressions are quiet
passes the first two checks of the run of a statement (no clock read, no unknown counter read), so the
output of a quiet query statement is the output of its query or {lit}`Output.unmodeled`,
by the third check, which is about faults. -/

/-- For every quiet statement, the statement reads no clock ({name}`Statement.readsClock`). Proof
sketch: apply {name}`Statement.Quiet.clockFree` to each expression. -/
theorem Statement.Quiet.readsClock {statement : Statement} (quiet : statement.Quiet) :
    statement.readsClock = false := by
  unfold Statement.readsClock
  simp only [List.any_eq_false]
  exact fun expression member => by simp [quiet.clockFree expression member]

/-- For every quiet statement, the statement reads no counter ({name}`Statement.counterReads` is
empty). Proof sketch: apply {name}`Statement.Quiet.counterFree`. -/
theorem Statement.Quiet.counterReads {statement : Statement} (quiet : statement.Quiet) :
    statement.counterReads = [] := by
  exact quiet.counterFree

/-- For every quiet statement and every counters, no counter that the statement reads is unknown
({name}`Counters.firstUnknown`), because it reads none. Proof sketch: it has no reads. -/
theorem Statement.Quiet.firstUnknown {statement : Statement} (quiet : statement.Quiet) (counters : Counters) :
    counters.firstUnknown statement.counterReads = none := by
  rw [quiet.counterReads, Counters.firstUnknown_nil]

end Resolved

end Belay.Sqlite.Model
