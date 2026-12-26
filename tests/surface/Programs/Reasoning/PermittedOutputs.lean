import Belay

set_option doc.verso true

/-! A permitted output ({name}`Belay.Sqlite.Model.Output.permitted`, ADR 0035 D9) built by hand.
Its condition is about every result that a predicate holds for, so the claims here are proved by
hand over the predicate. The compiled check tests its sampled reply. The kernel uses classical decision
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

/-- A result admitted by the predicate can differ from the stored sample. -/
example : Reply.Allowed permits sample (.rows [[2]]) :=
  Or.inr ⟨two, Or.inr rfl, by decide +kernel⟩

/-- Each observation gives the single row of either the sample or the extra result. -/
theorem observations (selected : Reply) (choice : Reply.Allowed permits sample selected) :
    selected = .rows [[1]] ∨ selected = .rows [[2]] := by
  cases selected with
  | rows xs =>
    have first (h : one.arrange xs) : Reply.rows xs = .rows [[1]] :=
      (Reply.allowed_rows_iff_of_unique (r := one) (permits := permits)
        (by decide +kernel) (.rows xs)).mp h
    rcases choice with own | ⟨result, holds, allowed⟩
    · exact Or.inl (first own)
    rcases holds with rfl | rfl
    · exact Or.inl (first allowed)
    · exact Or.inr ((Reply.allowed_rows_iff_of_unique (r := two) (permits := permits)
        (by decide +kernel) (.rows xs)).mp allowed)
  | done | error => contradiction

/-- The permission predicate and the stored sample both exclude the empty reply. -/
theorem checked : Reply.Checked permits (fun selected => selected ≠ .rows []) sample := by
  rw [Reply.checked_iff _ _ _ ⟨.rows [[1]], rfl⟩]
  intro selected choice
  rcases observations selected choice with rfl | rfl <;> simp

/-- The same claim over every observation ({name}`Reply.checked_iff`). -/
theorem all_observations :
    ∀ selected, Reply.Allowed permits sample selected → selected ≠ .rows [] :=
  (Reply.checked_iff permits _ sample ⟨.rows [[1]], rfl⟩).mp checked

/-- Success of one execution with this output ({name}`Sql.ExecutionSucceeds`), proved by hand:
the output is no error and the continuation holds for each observation. -/
theorem execution_succeeds :
    Sql.ExecutionSucceeds permits (fun selected => selected ≠ .rows []) sample :=
  ⟨rfl, checked⟩

-- A passing sample leaves an unlisted choice undecided. A failing sample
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

-- Check that our decision procedure reaches the classical fallback for unlisted branches.
/--
reduction got stuck at
  Classical.choice ⋯
-/
#guard_msgs (whitespace := lax, substring := true, error, drop info) in
example : Reply.Checked permits (fun selected => selected ≠ .rows []) sample := by
  decide

#print axioms checked
#print axioms execution_succeeds

end PermittedOutputs
