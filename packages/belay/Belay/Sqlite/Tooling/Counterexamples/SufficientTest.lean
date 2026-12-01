import Belay.Sqlite.Programs.Claims.SucceedsWithoutPermitted
import Belay.Sqlite.Programs.Claims.ListsOutputsDecision
import Belay.Sqlite.Programs.Reasoning.MigrationPattern

set_option doc.verso true

/-! The compiled tests that the screen of a claim uses ({lit}`Check.screenTerm`). A test that is
true proves its proposition. The screen only proposes candidates, and the kernel decides each of
them, so a test does not have to be exact. Programs need such tests: the decisions of
{name}`Belay.Sqlite.Sql.check` and {name}`Belay.Sqlite.Sql.SucceedsFrom` are classical at an
output {name}`Belay.Sqlite.Model.Output.permitted` (ADR 0035 D9) and are not compiled. -/

namespace Belay.Sqlite.Check

open Model

/-- A compiled test of a proposition: when {lit}`passes` is true, the proposition holds. A false
test proves nothing. -/
class SufficientTest (proposition : Prop) where
  /-- The compiled test. -/
  passes : Bool
  /-- A true test proves the proposition. -/
  sound : passes = true → proposition
  /-- False when a run of a program in the proposition reaches an output
  {name}`Model.Output.permitted`: the test is then false whether the proposition holds or not, so
  a false test does not show that the proposition can be false. The screen reports such a
  database as undecided. Use the default, true, for a test that is exact. -/
  listed : Bool := true

/-- The test of a decidable proposition is its decision. It is exact. The instance has a low
priority, so that the tests below replace the decisions that are not compiled. -/
instance (priority := low) SufficientTest.ofDecidable (proposition : Prop) [Decidable proposition] :
    SufficientTest proposition :=
  { passes := decide proposition, sound := of_decide_eq_true }

/-- The test of a check of a program is {name}`Sql.checkWithoutPermitted`. It is exact for runs
whose outputs list their results ({name}`Sql.checkWithoutPermitted_iff_of_listed`), which
{name}`Sql.listsOutputsFrom` decides. -/
instance SufficientTest.check {α : Type} (program : Sql α) (post : α → ExecutionContext → Prop)
    [∀ value state, Decidable (post value state)] (state : ExecutionContext) :
    SufficientTest (program.check post state) :=
  ⟨program.checkWithoutPermitted post state, Sql.check_of_checkWithoutPermitted,
    program.listsOutputsFrom state.clock state.index state.connection⟩

/-- The test of success of a program is {name}`Sql.succeedsFromWithoutPermitted`. It is exact for
runs whose outputs list their results ({name}`Sql.succeedsFromWithoutPermitted_iff_of_listed`),
which {name}`Sql.listsOutputsFrom` decides. -/
instance SufficientTest.succeedsFrom {α : Type} (program : Sql α) (clock : Option Clock)
    (index : Nat) (connection : Connection) :
    SufficientTest (program.SucceedsFrom clock index connection) :=
  ⟨program.succeedsFromWithoutPermitted clock index connection,
    Sql.succeedsFrom_of_succeedsFromWithoutPermitted,
    program.listsOutputsFrom clock index connection⟩

/-- The test of a conjunction is the conjunction of the tests of its parts. Its runs list their
results when the runs of both parts do. -/
instance SufficientTest.and (first second : Prop) [firstTest : SufficientTest first]
    [secondTest : SufficientTest second] : SufficientTest (first ∧ second) :=
  ⟨firstTest.passes && secondTest.passes, fun passes => by
    simp only [Bool.and_eq_true] at passes
    exact ⟨firstTest.sound passes.1, secondTest.sound passes.2⟩,
    firstTest.listed && secondTest.listed⟩

/-- The test of a disjunction is the disjunction of the tests of its parts, and its runs list their
results when the runs of both parts do. Without it, a
disjunction with a claim about a program falls back to its decision, which is not compiled.
Proof sketch: a true disjunction of tests has a true test, which proves its part. -/
instance SufficientTest.or (first second : Prop) [firstTest : SufficientTest first]
    [secondTest : SufficientTest second] : SufficientTest (first ∨ second) :=
  ⟨firstTest.passes || secondTest.passes, fun passes => by
    simp only [Bool.or_eq_true] at passes
    exact passes.imp firstTest.sound secondTest.sound,
    firstTest.listed && secondTest.listed⟩

/-- The test of the domain of a migration ({name}`Migration.Domain`) is the test of its predicate
and the test of success of the migration. -/
instance SufficientTest.domain {μ : Type} (migration : Sql μ) (pre : ExecutionContext → Prop)
    [DecidablePred pre] (state : ExecutionContext) :
    SufficientTest (Migration.Domain migration pre state) :=
  inferInstanceAs (SufficientTest (pre state ∧
    migration.SucceedsFrom state.clock state.index state.connection))

/-- The screen of a conclusion: true when the test of the proposition is false and its runs list
their results ({name}`SufficientTest.listed`), so the proposition can be false. Every database at
which the proposition is false and the runs list their results makes it true. -/
def SufficientTest.refutable (proposition : Prop) [test : SufficientTest proposition] : Bool :=
  !test.passes && test.listed

/-- The screen of a conclusion that the test cannot decide: true when the test of the proposition
is false and a run reaches an output {name}`Model.Output.permitted`
({name}`SufficientTest.listed`). -/
def SufficientTest.undecided (proposition : Prop) [test : SufficientTest proposition] : Bool :=
  !test.passes && !test.listed

/-- The screen of a premise: the screen of the rest of the claim, with the proof of the premise,
when the test of the premise is true, and false otherwise. -/
def SufficientTest.screenPremise (premise : Prop) [test : SufficientTest premise]
    (accepted : premise → Bool) : Bool :=
  if passes : test.passes = true then accepted (test.sound passes) else false

end Belay.Sqlite.Check
