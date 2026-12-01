import Belay.Sqlite.Programs.Claims.CheckWithoutPermitted

set_option doc.verso true

/-! The compiled decision of {lit}`Sql.ListsOutputsFrom`: whether each run of a program lists the
results of its outputs. The screen of {lit}`#sql_check` reads it to tell a claim that is false on
a database from a claim that the compiled checks cannot decide there, because a run reaches an
output {name}`Belay.Sqlite.Model.Output.permitted`. -/

namespace Belay.Sqlite
open Model

/-- The compiled decision of {name}`Sql.ListsOutputsFrom`: a pure program and a stopped step give
true; a continuing step gives true when each execution has an output that is not
{name}`Output.permitted` and the decision is true after each observation of that output
({name}`OutputChoice.checkedWithoutPermitted`). -/
def Sql.listsOutputsFrom {α : Type} (clock : Option Clock) (index : Nat) (connection : Connection) :
    Sql α → Bool
  | .pure _ => true
  | .exec statement values rest =>
    match runScriptStep runContext clock index connection statement values with
    | .ended _ => true
    | .continued actual next others =>
      (RunStep.continued actual next others).executions.all fun found =>
        OutputChoice.checkedWithoutPermitted
          (fun output => (rest output).listsOutputsFrom clock (index + 1) found.next) found.output

/-- For every program, clock, statement index and connection: the compiled decision is true
exactly when {name}`Sql.ListsOutputsFrom` holds. Proof sketch: induction on the program; a
continuing step uses {name}`OutputChoice.checkedWithoutPermitted_iff` with a predicate that is
always true. -/
theorem Sql.listsOutputsFrom_iff {α : Type} (program : Sql α) (clock : Option Clock)
    (index : Nat) (connection : Connection) :
    program.listsOutputsFrom clock index connection = true ↔
      program.ListsOutputsFrom clock index connection := by
  induction program generalizing index connection with
  | pure value => simp [Sql.listsOutputsFrom, Sql.ListsOutputsFrom]
  | exec statement values rest later =>
    cases step : runScriptStep runContext clock index connection statement values with
    | ended reason => simp [Sql.listsOutputsFrom, Sql.ListsOutputsFrom, step]
    | continued actual next others =>
      have each (found : StatementExecution) :=
        OutputChoice.checkedWithoutPermitted_iff
          (permits := runScriptPermits runContext clock index connection statement values)
          (predicate := fun _ => True)
          (listed := fun seen => (rest seen).ListsOutputsFrom clock (index + 1) found.next)
          (test := fun output => (rest output).listsOutputsFrom clock (index + 1) found.next)
          (actual := found.output) fun selected _ => by
            rw [later selected (index + 1) found.next, true_and]
      simp only [Sql.listsOutputsFrom, Sql.ListsOutputsFrom, step, List.all_eq_true]
      constructor
      · intro all found member
        exact ((each found).mp (all found member)).2
      · intro listed found member
        refine (each found).mpr ⟨?_, listed found member⟩
        cases found.output <;> simp [OutputChoice.Checked]

end Belay.Sqlite
