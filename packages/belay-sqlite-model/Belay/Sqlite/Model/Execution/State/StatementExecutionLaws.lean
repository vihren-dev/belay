module

public import Belay.Sqlite.Model.Execution.Dispatch.AdvanceRun
public import Belay.Sqlite.Model.Execution.Dispatch.ConnectionStep
public import Belay.Sqlite.Model.Execution.Dispatch.StepOutput
public import Belay.Sqlite.Model.Execution.Dispatch.StatementExecution
import all Belay.Sqlite.Model.Execution.Dispatch.AdvanceRun
import all Belay.Sqlite.Model.Execution.Dispatch.ConnectionStep
import all Belay.Sqlite.Model.Execution.Dispatch.StatementExecution
import all Belay.Sqlite.Model.Execution.Dispatch.StepOutput
import all Belay.Sqlite.Model.Execution.State.Connection
import all Belay.Sqlite.Model.Execution.State.Output
import all Belay.Sqlite.Model.Execution.State.SqlState
import all Belay.Sqlite.Model.Execution.State.StatementRun

public section

set_option doc.verso true

/-! Laws of the executions of a statement (ADR 0019, D4, amended 2026-10-25). They are a module apart
from {lit}`StatementExecution.lean`, so that the definitions need no proof. -/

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
  simp only [StatementExecution.ofRun] at built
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
  simp only [StatementExecution.ofRun] at built
  cases produced : Output.ofStep value parameters resolved connection.state alternative.toRun
      (advanceRun index resolved connection.state alternative.toRun) with
  | unmodeled reason => simp [produced, Except.map] at built
  | rows rows | done count | error reason | oneOf results | permitted result =>
    all_goals
      simp only [produced, Except.map] at built
      injection built with same
      subst same
      rfl

end Belay.Sqlite.Model
