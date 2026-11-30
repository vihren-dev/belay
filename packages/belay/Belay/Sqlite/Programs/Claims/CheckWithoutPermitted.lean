import Belay.Sqlite.Programs.Claims.OutputsWithoutPermitted

set_option doc.verso true

/-! The compiled checks of programs (ADR 0035 D9, rule (p2)). The kernel decisions of
{name}`Belay.Sqlite.Sql.check` and {name}`Belay.Sqlite.Sql.SucceedsFrom` are classical at a step
whose output is {name}`Belay.Sqlite.Model.Output.permitted`, so they are not compiled. The checks
here are compiled and give false at such a step. A true result proves the claim; for a run whose
outputs all list their results ({lit}`Sql.ListsOutputsFrom`, below), a false result
refutes it. -/

namespace Belay.Sqlite
open Model

/-- The outputs of every run of the program from this clock, statement index and connection list
their results: at each step that continues, each execution has an output that is not
{name}`Output.permitted`, and the same holds for the continuation after each observation of that
output. A step that stops adds no condition. -/
def Sql.ListsOutputsFrom {α : Type} (clock : Option Clock) (index : Nat) (connection : Connection) :
    Sql α → Prop
  | .pure _ => True
  | .exec statement values rest =>
    match runScriptStep runContext clock index connection statement values with
    | .ended _ => True
    | .continued output next others =>
      ∀ found ∈ (RunStep.continued output next others).executions,
        OutputChoice.Listed (runScriptPermits runContext clock index connection statement values)
          found.output (fun seen => (rest seen).ListsOutputsFrom clock (index + 1) found.next)

/-- The compiled check of {name}`Sql.check`: a pure program checks its postcondition; a stopped
step gives false; a continuing step checks each execution with
{name}`OutputChoice.checkedWithoutPermitted`, so it gives false at an {name}`Output.permitted`. -/
def Sql.checkWithoutPermitted {α : Type} (program : Sql α) (post : α → ExecutionContext → Prop)
    [∀ value state, Decidable (post value state)] (state : ExecutionContext) : Bool :=
  match program with
  | .pure value => decide (post value state)
  | .exec statement values rest =>
    match runScriptStep runContext state.clock state.index state.connection statement values with
    | .ended _ => false
    | .continued actual connection others =>
      (RunStep.continued actual connection others).executions.all fun found =>
        OutputChoice.checkedWithoutPermitted
          (fun output => (rest output).checkWithoutPermitted post (state.next output found.next))
          found.output
termination_by structural program

/-- For every program, decidable postcondition and context: the compiled check is true exactly
when the program checks ({name}`Sql.check`) and its runs list their results
({name}`Sql.ListsOutputsFrom`). Plain words: the compiled check is exact for runs without a
permitted output, and false for runs with one. Proof sketch: induction on the program; a continuing
step uses {name}`Sql.check_continued`, {name}`OutputChoice.forall_iff` and
{name}`OutputChoice.checkedWithoutPermitted_iff` with the induction hypothesis. -/
theorem Sql.checkWithoutPermitted_iff {α : Type} (program : Sql α)
    (post : α → ExecutionContext → Prop)
    [∀ value state, Decidable (post value state)] (state : ExecutionContext) :
    program.checkWithoutPermitted post state = true ↔
      program.check post state ∧
          program.ListsOutputsFrom state.clock state.index state.connection := by
  induction program generalizing state with
  | pure value =>
    simp [Sql.checkWithoutPermitted, Sql.ListsOutputsFrom, Sql.check_pure]
  | exec statement values rest later =>
    cases step : runScriptStep runContext state.clock state.index state.connection statement values
        with
    | ended reason =>
      simp only [Sql.checkWithoutPermitted, step, Bool.false_eq_true, false_iff]
      exact fun ⟨checked, _⟩ => Sql.check_stopped step post checked
    | continued actual connection others =>
      have each (found : StatementExecution) :
          OutputChoice.checkedWithoutPermitted
            (fun output => (rest output).checkWithoutPermitted post (state.next output found.next))
            found.output = true ↔
          OutputChoice.Checked
              (runScriptPermits runContext state.clock state.index state.connection statement
                  values)
              (fun output => (rest output).check post (state.next output found.next)) found.output ∧
            OutputChoice.Listed
              (runScriptPermits runContext state.clock state.index state.connection statement
                  values)
              found.output
              (fun seen => (rest seen).ListsOutputsFrom state.clock (state.index + 1) found.next) :=
        OutputChoice.checkedWithoutPermitted_iff fun selected _ =>
          later selected (state.next selected found.next)
      simp only [Sql.checkWithoutPermitted, Sql.ListsOutputsFrom, step, List.all_eq_true,
        Sql.check_continued step post]
      constructor
      · intro all
        exact ⟨fun found member => (OutputChoice.forall_iff _ _ _).mpr ((each found).mp
          (all found member)).1, fun found member => ((each found).mp (all found member)).2⟩
      · rintro ⟨checked, listed⟩ found member
        exact (each found).mpr ⟨(OutputChoice.forall_iff _ _ _).mp (checked found member),
          listed found member⟩

/-- For every program, decidable postcondition and context: a true compiled check proves
{name}`Sql.check`. Plain words: the compiled check is sound. Proof sketch:
{name}`Sql.checkWithoutPermitted_iff`. -/
theorem Sql.check_of_checkWithoutPermitted {α : Type} {program : Sql α}
    {post : α → ExecutionContext → Prop} [∀ value state, Decidable (post value state)]
    {state : ExecutionContext} (passes : program.checkWithoutPermitted post state = true) :
    program.check post state :=
  ((Sql.checkWithoutPermitted_iff program post state).mp passes).1

/-- For every program, decidable postcondition and context whose runs list their results: the
compiled check is true exactly when {name}`Sql.check` holds. Plain words: without a permitted
output, the compiled check is exact. Proof sketch: {name}`Sql.checkWithoutPermitted_iff`. -/
theorem Sql.checkWithoutPermitted_iff_of_listed {α : Type} {program : Sql α}
    {post : α → ExecutionContext → Prop} [∀ value state, Decidable (post value state)]
    {state : ExecutionContext}
    (listed : program.ListsOutputsFrom state.clock state.index state.connection) :
    program.checkWithoutPermitted post state = true ↔ program.check post state :=
  (Sql.checkWithoutPermitted_iff program post state).trans (and_iff_left listed)

end Belay.Sqlite
