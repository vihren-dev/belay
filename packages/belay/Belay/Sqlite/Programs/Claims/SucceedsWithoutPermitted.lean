import Belay.Sqlite.Programs.Claims.CheckWithoutPermitted

set_option doc.verso true

/-! The compiled check of success ({name}`Belay.Sqlite.Sql.SucceedsFrom`), without the results that
an {name}`Belay.Sqlite.Model.Output.permitted` does not list (ADR 0035 D9, rule (p2)). -/

namespace Belay.Sqlite
open Model

/-- The compiled check of {name}`Sql.SucceedsFrom`: a pure program succeeds; a stopped step gives
false; a continuing step checks each execution with {name}`Sql.executionSucceedsWithoutPermitted`,
so it gives false at an {name}`Output.permitted`. -/
def Sql.succeedsFromWithoutPermitted {α : Type} (clock : Option Clock) (index : Nat)
    (connection : Connection) : Sql α → Bool
  | .pure _ => true
  | .exec statement values rest =>
    match runScriptStep runContext clock index connection statement values with
    | .ended _ => false
    | .continued output next others =>
      (RunStep.continued output next others).executions.all fun found =>
        Sql.executionSucceedsWithoutPermitted
          (fun seen => (rest seen).succeedsFromWithoutPermitted clock (index + 1) found.next)
          found.output

/-- For every program, clock, statement index and connection: the compiled check is true exactly
when the program succeeds ({name}`Sql.SucceedsFrom`) and its runs list their results
({name}`Sql.ListsOutputsFrom`). Plain words: the compiled check of success is exact for runs
without a permitted output, and false for runs with one. Proof sketch: induction on the program;
a continuing step uses {name}`Sql.executionSucceedsWithoutPermitted_iff` with the induction
hypothesis. -/
theorem Sql.succeedsFromWithoutPermitted_iff {α : Type} (program : Sql α) (clock : Option Clock) :
    ∀ (index : Nat) (connection : Connection),
      program.succeedsFromWithoutPermitted clock index connection = true ↔
        program.SucceedsFrom clock index connection ∧
            program.ListsOutputsFrom clock index connection := by
  induction program with
  | pure value => intro index connection; simp [Sql.succeedsFromWithoutPermitted,
      Sql.SucceedsFrom, Sql.ListsOutputsFrom]
  | exec statement values rest later =>
    intro index connection
    cases step : runScriptStep runContext clock index connection statement values with
    | ended reason =>
      simp [Sql.succeedsFromWithoutPermitted, Sql.SucceedsFrom, step]
    | continued output next others =>
      simp only [Sql.succeedsFromWithoutPermitted, Sql.SucceedsFrom, Sql.ListsOutputsFrom, step,
        List.all_eq_true, ← forall_and]
      exact forall_congr' fun found => forall_congr' fun _ =>
        Sql.executionSucceedsWithoutPermitted_iff fun seen _ => later seen (index + 1) found.next

/-- For every program, clock, statement index and connection: a true compiled check proves
{name}`Sql.SucceedsFrom`. Plain words: the compiled check of success is sound. Proof sketch:
{name}`Sql.succeedsFromWithoutPermitted_iff`. -/
theorem Sql.succeedsFrom_of_succeedsFromWithoutPermitted {α : Type} {program : Sql α}
    {clock : Option Clock} {index : Nat} {connection : Connection}
    (passes : program.succeedsFromWithoutPermitted clock index connection = true) :
    program.SucceedsFrom clock index connection :=
  ((Sql.succeedsFromWithoutPermitted_iff program clock index connection).mp passes).1

/-- For every program, clock, statement index and connection whose runs list their results: the
compiled check is true exactly when {name}`Sql.SucceedsFrom` holds. Plain words: without a
permitted output, the compiled check of success is exact. Proof sketch:
{name}`Sql.succeedsFromWithoutPermitted_iff`. -/
theorem Sql.succeedsFromWithoutPermitted_iff_of_listed {α : Type} {program : Sql α}
    {clock : Option Clock} {index : Nat} {connection : Connection}
    (listed : program.ListsOutputsFrom clock index connection) :
    program.succeedsFromWithoutPermitted clock index connection = true ↔
      program.SucceedsFrom clock index connection :=
  (Sql.succeedsFromWithoutPermitted_iff program clock index connection).trans (and_iff_left listed)

end Belay.Sqlite
