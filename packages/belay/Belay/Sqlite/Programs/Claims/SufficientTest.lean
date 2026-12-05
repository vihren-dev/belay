import Belay.Sqlite.Model

set_option doc.verso true

/-! Sound three-valued tests for propositions about SQLite. The caller can use the proof
attached to either definite outcome. -/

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
  ⟨if proposition then .holds else .fails, by split <;> simp_all, by split <;> simp_all⟩

/-- Apply a test to an equivalent claim. Both claims have the same outcome. -/
@[instance_reducible] def SufficientTest.transfer {p q : Prop} (test : SufficientTest p)
    (law : p ↔ q) : SufficientTest q :=
  ⟨test.outcome, fun h => law.mp (test.holds_of_outcome h),
    fun h proof => test.false_of_outcome h (law.mpr proof)⟩

/-- The test of a negation swaps the outcomes holds and fails of the test of its part
({name}`TestOutcome.not`). -/
instance SufficientTest.not (proposition : Prop) [test : SufficientTest proposition] :
    SufficientTest (¬ proposition) :=
  ⟨test.outcome.not,
    fun outcome => test.false_of_outcome (by revert outcome; cases test.outcome <;> decide),
    fun outcome negation => negation
      (test.holds_of_outcome (by revert outcome; cases test.outcome <;> decide))⟩

/-- The test of a conjunction combines the tests of its parts by {name}`TestOutcome.and`: it fails
when one part fails, also when the other part is undecided. Compiled code computes the second
test only when the first test does not fail. -/
@[macro_inline] instance SufficientTest.and (first second : Prop) [firstTest : SufficientTest first]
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
claim about a program falls back to its decision, which is not compiled. Compiled code
computes the second test only when the first test does not hold. -/
@[macro_inline] instance SufficientTest.or (first second : Prop) [firstTest : SufficientTest first]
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
conclusion fails. Compiled code computes the test of the conclusion only when the test of the
premise does not fail. -/
@[macro_inline] instance SufficientTest.implies (premise conclusion : Prop)
    [premiseTest : SufficientTest premise] [conclusionTest : SufficientTest conclusion] :
    SufficientTest (premise → conclusion) :=
  ⟨premiseTest.outcome.implies conclusionTest.outcome, fun outcome => by
    revert outcome premiseTest conclusionTest
    intro ⟨one, _, failsOne⟩ ⟨two, holdsTwo, _⟩
    cases one <;> cases two <;> simp_all [TestOutcome.implies, TestOutcome.or, TestOutcome.not],
  fun outcome => by
    revert outcome premiseTest conclusionTest
    intro ⟨one, holdsOne, _⟩ ⟨two, _, failsTwo⟩
    cases one <;> cases two <;> simp_all [TestOutcome.implies, TestOutcome.or, TestOutcome.not]⟩

end Belay.Sqlite.Check
