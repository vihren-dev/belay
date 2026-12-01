import Belay.Sqlite.Programs.Claims.SucceedsWithoutPermitted
import Belay.Sqlite.Programs.Claims.ListsOutputsDecision
import Belay.Sqlite.Programs.Reasoning.MigrationPattern

set_option doc.verso true

/-! The compiled tests that the screen of a claim uses ({lit}`Check.screenTerm`). A test says that
its proposition holds, that it is false, or that the test cannot decide it, and each of the first
two answers comes with a proof. Programs need such tests: the decisions of
{name}`Belay.Sqlite.Sql.check` and {name}`Belay.Sqlite.Sql.SucceedsFrom` are classical at an
output {name}`Belay.Sqlite.Model.Output.permitted` (ADR 0035 D9) and are not compiled. -/

namespace Belay.Sqlite.Check

open Model

/-- The result of a compiled test of a proposition ({lit}`SufficientTest`). -/
inductive TestOutcome where
  /-- The proposition holds. -/
  | holds
  /-- The proposition is false. -/
  | fails
  /-- The test cannot decide the proposition, for example because a run of a program in it
  reaches an output {name}`Model.Output.permitted`. -/
  | undecided
  deriving DecidableEq, Repr, Inhabited

namespace TestOutcome

/-- The outcome of a Boolean test that is exact when {lit}`exact` is true: holds when the test
passes, else fails when the test is exact, else undecided. For example,
{assert}`TestOutcome.ofTests false true = .fails` and
{assert}`TestOutcome.ofTests false false = .undecided`. -/
def ofTests (passes exact : Bool) : TestOutcome :=
  if passes then .holds else if exact then .fails else .undecided

/-- The outcome of a negation: holds and fails change places, undecided stays. -/
def not : TestOutcome → TestOutcome
  | .holds => .fails
  | .fails => .holds
  | .undecided => .undecided

/-- The outcome of a conjunction: fails when one part fails, holds when both parts hold, else
undecided. The second part is computed only when the first part does not fail. For example,
{assert}`TestOutcome.fails.and .undecided = .fails`. -/
@[macro_inline] def and (first second : TestOutcome) : TestOutcome :=
  match first with
  | .fails => .fails
  | .holds => second
  | .undecided => match second with
    | .fails => .fails
    | .holds | .undecided => .undecided

/-- The outcome of a disjunction: holds when one part holds, fails when both parts fail, else
undecided. The second part is computed only when the first part does not hold. For example,
{assert}`TestOutcome.holds.or .undecided = .holds`. -/
@[macro_inline] def or (first second : TestOutcome) : TestOutcome :=
  match first with
  | .holds => .holds
  | .fails => second
  | .undecided => match second with
    | .holds => .holds
    | .fails | .undecided => .undecided

/-- The outcome of an implication: holds when the premise fails or the conclusion holds, fails
when the premise holds and the conclusion fails, else undecided. The conclusion is computed only
when the premise does not fail. For example,
{assert}`TestOutcome.fails.implies .undecided = .holds`. -/
@[macro_inline] def implies (premise conclusion : TestOutcome) : TestOutcome :=
  premise.not.or conclusion

/-- For all flags: {name}`ofTests` holds exactly when the test passes. Proof sketch: check the
four values of the two flags. -/
theorem ofTests_eq_holds {passes exact : Bool} : ofTests passes exact = .holds ↔ passes = true := by
  cases passes <;> cases exact <;> decide

/-- For all flags: {name}`ofTests` fails exactly when the test does not pass and is exact. Proof
sketch: check the four values of the two flags. -/
theorem ofTests_eq_fails {passes exact : Bool} :
    ofTests passes exact = .fails ↔ passes = false ∧ exact = true := by
  cases passes <;> cases exact <;> decide

end TestOutcome

/-- A compiled test of a proposition. Its outcome {name}`TestOutcome.holds` proves the proposition,
and its outcome {name}`TestOutcome.fails` proves the negation. The outcome
{name}`TestOutcome.undecided` proves nothing. Give the outcome undecided when a run of a program
in the proposition reaches an output {name}`Model.Output.permitted` and the test cannot decide the
proposition there. -/
class SufficientTest (proposition : Prop) where
  /-- The compiled outcome. -/
  outcome : TestOutcome
  /-- For this proposition: if the outcome is {name}`TestOutcome.holds`, the proposition holds. -/
  holds_of_outcome : outcome = .holds → proposition
  /-- For this proposition: if the outcome is {name}`TestOutcome.fails`, the proposition is false.
  The screen relies on this law: it proposes a database as a counterexample only when the
  outcome of the conclusion fails there. -/
  false_of_outcome : outcome = .fails → ¬ proposition

/-- The test of a decidable proposition is its decision. It is exact. The instance has a low
priority, so that the tests below replace the decisions that are not compiled. -/
instance (priority := low) SufficientTest.ofDecidable (proposition : Prop) [Decidable proposition] :
    SufficientTest proposition :=
  ⟨.ofTests (decide proposition) true,
    fun outcome => of_decide_eq_true (TestOutcome.ofTests_eq_holds.mp outcome),
    fun outcome => of_decide_eq_false (TestOutcome.ofTests_eq_fails.mp outcome).1⟩

/-- The test of a check of a program is {name}`Sql.checkWithoutPermitted`. It is exact for runs
whose outputs list their results ({name}`Sql.checkWithoutPermitted_iff_of_listed`), which
{name}`Sql.listsOutputsFrom` decides; other runs are undecided when the compiled check is false. -/
instance SufficientTest.check {α : Type} (program : Sql α) (post : α → ExecutionContext → Prop)
    [∀ value state, Decidable (post value state)] (state : ExecutionContext) :
    SufficientTest (program.check post state) :=
  ⟨.ofTests (program.checkWithoutPermitted post state)
      (program.listsOutputsFrom state.clock state.index state.connection),
    fun outcome => Sql.check_of_checkWithoutPermitted (TestOutcome.ofTests_eq_holds.mp outcome),
    fun outcome holds => by
      have ⟨passes, listed⟩ := TestOutcome.ofTests_eq_fails.mp outcome
      have exact := Sql.checkWithoutPermitted_iff_of_listed (post := post)
        ((Sql.listsOutputsFrom_iff _ _ _ _).mp listed)
      simp [exact.mpr holds] at passes⟩

/-- The test of success of a program is {name}`Sql.succeedsFromWithoutPermitted`. It is exact for
runs whose outputs list their results ({name}`Sql.succeedsFromWithoutPermitted_iff_of_listed`),
which {name}`Sql.listsOutputsFrom` decides; other runs are undecided when the compiled check is
false. -/
instance SufficientTest.succeedsFrom {α : Type} (program : Sql α) (clock : Option Clock)
    (index : Nat) (connection : Connection) :
    SufficientTest (program.SucceedsFrom clock index connection) :=
  ⟨.ofTests (program.succeedsFromWithoutPermitted clock index connection)
      (program.listsOutputsFrom clock index connection),
    fun outcome =>
      Sql.succeedsFrom_of_succeedsFromWithoutPermitted (TestOutcome.ofTests_eq_holds.mp outcome),
    fun outcome holds => by
      have ⟨passes, listed⟩ := TestOutcome.ofTests_eq_fails.mp outcome
      have exact := Sql.succeedsFromWithoutPermitted_iff_of_listed
        ((Sql.listsOutputsFrom_iff _ _ _ _).mp listed)
      simp [exact.mpr holds] at passes⟩

/-- The test of a negation swaps the outcomes holds and fails of the test of its part
({name}`TestOutcome.not`). -/
instance SufficientTest.not (proposition : Prop) [test : SufficientTest proposition] :
    SufficientTest (¬ proposition) :=
  ⟨test.outcome.not,
    fun outcome => test.false_of_outcome (by revert outcome; cases test.outcome <;> decide),
    fun outcome negation => negation
      (test.holds_of_outcome (by revert outcome; cases test.outcome <;> decide))⟩

/-- The test of a conjunction combines the tests of its parts by {name}`TestOutcome.and`: it fails
when one part fails, also when the other part is undecided. -/
instance SufficientTest.and (first second : Prop) [firstTest : SufficientTest first]
    [secondTest : SufficientTest second] : SufficientTest (first ∧ second) :=
  ⟨firstTest.outcome.and secondTest.outcome, fun outcome => by
    revert outcome firstTest secondTest
    intro ⟨one, holdsOne, _⟩ ⟨two, holdsTwo, _⟩
    cases one <;> cases two <;> simp_all [TestOutcome.and],
  fun outcome => by
    revert outcome firstTest secondTest
    intro ⟨one, _, failsOne⟩ ⟨two, _, failsTwo⟩
    cases one <;> cases two <;> simp_all [TestOutcome.and]⟩

/-- The test of a disjunction combines the tests of its parts by {name}`TestOutcome.or`: it holds
when one part holds, also when the other part is undecided. Without it, a disjunction with a
claim about a program falls back to its decision, which is not compiled. -/
instance SufficientTest.or (first second : Prop) [firstTest : SufficientTest first]
    [secondTest : SufficientTest second] : SufficientTest (first ∨ second) :=
  ⟨firstTest.outcome.or secondTest.outcome, fun outcome => by
    revert outcome firstTest secondTest
    intro ⟨one, holdsOne, _⟩ ⟨two, holdsTwo, _⟩
    cases one <;> cases two <;> simp_all [TestOutcome.or],
  fun outcome => by
    revert outcome firstTest secondTest
    intro ⟨one, _, failsOne⟩ ⟨two, _, failsTwo⟩
    cases one <;> cases two <;> simp_all [TestOutcome.or]⟩

/-- The test of an implication combines the tests of its parts by {name}`TestOutcome.implies`: it
holds when the premise fails or the conclusion holds, and fails when the premise holds and the
conclusion fails. -/
instance SufficientTest.implies (premise conclusion : Prop) [premiseTest : SufficientTest premise]
    [conclusionTest : SufficientTest conclusion] : SufficientTest (premise → conclusion) :=
  ⟨premiseTest.outcome.implies conclusionTest.outcome, fun outcome => by
    revert outcome premiseTest conclusionTest
    intro ⟨one, _, failsOne⟩ ⟨two, holdsTwo, _⟩
    cases one <;> cases two <;> simp_all [TestOutcome.implies, TestOutcome.or, TestOutcome.not],
  fun outcome => by
    revert outcome premiseTest conclusionTest
    intro ⟨one, holdsOne, _⟩ ⟨two, _, failsTwo⟩
    cases one <;> cases two <;> simp_all [TestOutcome.implies, TestOutcome.or, TestOutcome.not]⟩

/-- The test of the domain of a migration ({name}`Migration.Domain`) is the test of its predicate
and the test of success of the migration. -/
instance SufficientTest.domain {μ : Type} (migration : Sql μ) (pre : ExecutionContext → Prop)
    [DecidablePred pre] (state : ExecutionContext) :
    SufficientTest (Migration.Domain migration pre state) :=
  inferInstanceAs (SufficientTest (pre state ∧
    migration.SucceedsFrom state.clock state.index state.connection))

end Belay.Sqlite.Check
