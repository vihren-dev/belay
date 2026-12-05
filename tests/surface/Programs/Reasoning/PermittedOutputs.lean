import Belay

set_option doc.verso true

/-! A permitted output ({name}`Belay.Sqlite.Model.Output.permitted`, ADR 0035 D9) built by hand.
Its condition is about every result that a predicate holds for, so the claims here are proved by
hand over the predicate. The compiled check tests its raw branch. The kernel uses classical decision
for the unlisted branches. -/

namespace PermittedOutputs
open Belay.Sqlite Belay.Sqlite.Model

/-- The result with the one row {lit}`1`. -/
def one : Bags.Ranked (List Value) := [Bags.Bag.ofList [[1]]]

/-- The result with the one row {lit}`2`. -/
def two : Bags.Ranked (List Value) := [Bags.Bag.ofList [[2]]]

/-- A predicate of permitted results: SQLite may give the result {name}`one` or {name}`two`. -/
def permits (result : Bags.Ranked (List Value)) : Prop := result = one ∨ result = two

/-- A permitted output, with {name}`one` as its sample. -/
def sample : Output := .permitted one

/-- A permitted result is an observation of the output. -/
example : OutputChoice permits sample (.rows two) := OutputChoice.permitted (Or.inr rfl)

/-- Every observation of the output is the output or the rows of a permitted result. -/
theorem observations (selected : Output) (choice : OutputChoice permits sample selected) :
    selected = sample ∨ selected = .rows one ∨ selected = .rows two := by
  rcases choice with same | ⟨result, holds, rfl⟩
  · exact Or.inl same
  · rcases holds with rfl | rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)

/-- The condition {name}`OutputChoice.Checked` at the output, proved by hand over the predicate:
no observation is the empty result. -/
theorem checked : OutputChoice.Checked permits (fun selected => selected ≠ .rows []) sample := by
  refine ⟨by simp [sample], fun result holds => ?_⟩
  rcases holds with rfl | rfl <;> simp [one, two]

/-- The same claim over every observation ({name}`OutputChoice.forall_iff`). -/
theorem all_observations :
    ∀ selected, OutputChoice permits sample selected → selected ≠ .rows [] :=
  (OutputChoice.forall_iff permits sample _).mpr checked

/-- Success of one execution with this output ({name}`Sql.ExecutionSucceeds`), proved by hand:
the output is no error and the continuation holds for each observation. -/
theorem execution_succeeds :
    Sql.ExecutionSucceeds permits (fun selected => selected ≠ .rows []) sample :=
  ⟨rfl, checked⟩

-- A passing raw continuation leaves an unlisted choice undecided. A failing raw continuation
-- refutes the check. A listed choice with passing continuations passes.
open Check in
#guard (SufficientTest.choices permits (fun _ => True) (fun _ => inferInstance) sample).outcome ==
  TestOutcome.undecided
open Check in
#guard (SufficientTest.choices permits (fun _ => False) (fun _ => inferInstance) sample).outcome ==
  TestOutcome.fails
open Check in
#guard (SufficientTest.choices permits (fun _ => True) (fun _ => inferInstance)
  (.oneOf [one, two])).outcome == TestOutcome.holds

/-- Compiled code that never ends. It stands for a test whose outcome is expensive. -/
partial def neverEnds (count : Nat) : Check.TestOutcome := neverEnds (count + 1)

/-- The outcome undecided for the kernel. Compiled code runs {name}`neverEnds` in its place. -/
@[implemented_by neverEnds] def expensiveOutcome (_ : Nat) : Check.TestOutcome := .undecided

/-- A proposition whose compiled test never ends ({name}`expensiveOutcome`). -/
def Expensive (_ : Nat) : Prop := True

/-- The test of {name}`Expensive` has the outcome {name}`expensiveOutcome`. So a check does not
end when compiled code computes this test. -/
instance (count : Nat) : Check.SufficientTest (Expensive count) :=
  ⟨expensiveOutcome count, by simp [expensiveOutcome], by simp [expensiveOutcome]⟩

/-- The outcomes of a disjunction whose first part holds and of an implication whose premise
fails, each with {name}`Expensive` as its second part. -/
def decidedByFirstPart (count : Nat) : Check.TestOutcome × Check.TestOutcome :=
  (Check.SufficientTest.outcome (True ∨ Expensive count),
    Check.SufficientTest.outcome (False → Expensive count))

-- `SufficientTest.or` and `SufficientTest.implies` do not compute the second part when the first
-- part decides the outcome. If they compute it, this check does not end.
#guard decidedByFirstPart 0 == (.holds, .holds)

/--
error: Tactic `decide` failed for proposition
  OutputChoice.Checked permits (fun selected => selected ≠ Output.rows []) sample
because its `Decidable` instance
  OutputChoice.decidableChecked permits (fun selected => selected ≠ Output.rows []) sample
did not reduce to `isTrue` or `isFalse`.

After unfolding the instances `Classical.propDecidable`, `OutputChoice.decidableChecked`, and
`PermittedResults.decideClassically`, reduction got stuck at the `Decidable` instance
  Classical.choice ⋯

Hint: Reduction got stuck on `Classical.choice`, which indicates that a `Decidable` instance is
defined using classical reasoning, proving an instance exists rather than giving a concrete
construction. The `decide` tactic works by evaluating a decision procedure via reduction, and it
cannot make progress with such instances. This can occur due to the `open scoped Classical`
command, which enables the instance `Classical.propDecidable`.
-/
#guard_msgs (whitespace := lax, error, drop info) in
example : OutputChoice.Checked permits (fun selected => selected ≠ .rows []) sample := by
  decide

#print axioms checked
#print axioms execution_succeeds

end PermittedOutputs
