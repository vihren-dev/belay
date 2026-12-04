import Belay.Sqlite.Programs.Claims.SufficientTest
import Belay.Sqlite.Programs.Claims.Queries

set_option doc.verso true

/-! Compiled query tests decide row properties on listed outputs. At a permitted output,
a failing sample refutes the property and a passing sample leaves it undecided. -/

namespace Belay.Sqlite
open Model Check

/-- Test a row property on the result of an output. A listed output gives a definite
answer. A permitted sample refutes the claim when it fails the property. When it passes,
the other results still need a proof. -/
instance Output.testResult (permits property : Bags.Ranked (List Value) → Prop)
    [DecidablePred property] (out : Output) : SufficientTest (out.returnsResult permits property) :=
  match out with
  | .rows r => SufficientTest.ofDecidable (property r)
  | .oneOf rs => SufficientTest.ofDecidable (rs ≠ [] ∧ ∀ r ∈ rs, property r)
  | .permitted r =>
    if h : property r then ⟨.undecided, by simp, by simp⟩
    else ⟨.fails, by simp, fun _ claim => h claim.1⟩
  | .done _ | .error _ | .unmodeled _ => SufficientTest.ofDecidable False

/-- The test of a decidable proposition always gives a definite answer.
Proof sketch: split on its decision. -/
private theorem decided_exact (p : Prop) [Decidable p] :
    (SufficientTest.ofDecidable p).outcome ≠ .undecided := by
  change (if p then TestOutcome.holds else .fails) ≠ _
  split <;> decide

/-- For every predicate and decidable property, the result test gives a definite answer
on any output that lists its results. Proof sketch: each listed case uses its decision. -/
theorem Output.testResult_exact (permits property : Bags.Ranked (List Value) → Prop)
    [DecidablePred property] (out : Output) (listed : out.isPermitted = false) :
    (Output.testResult permits property out).outcome ≠ .undecided := by
  cases out <;> first | exact decided_exact _ | contradiction

/-- The compiled test of {name}`Run.returnsResult` for a decidable row property. For example,
use a nonzero row count to check row presence. A run with no value or with other than one
output fails. A run with one output uses {name}`Output.testResult`. -/
instance Run.testResult {α : Type} (run : Run α)
    (property : Bags.Ranked (List Value) → Prop) [DecidablePred property] :
    SufficientTest (run.returnsResult property) := by
  unfold Run.returnsResult
  refine @SufficientTest.and _ _ (SufficientTest.ofDecidable (run.value.isSome = true)) ?_
  cases run.outputs with
  | nil => exact SufficientTest.ofDecidable False
  | cons out rest =>
    cases rest with
    | nil => exact Output.testResult _ _ out
    | cons _ _ => exact SufficientTest.ofDecidable False

/-- For every run and decidable row property, if every output lists its results,
{name}`Run.testResult` gives a definite answer. Proof sketch: inspect the value and outputs.
Only a singleton needs {name}`Output.testResult_exact`. -/
theorem Run.testResult_exact {α : Type} (run : Run α)
    (property : Bags.Ranked (List Value) → Prop) [DecidablePred property]
    (listed : ∀ out ∈ run.outputs, out.isPermitted = false) :
    (run.testResult property).outcome ≠ .undecided := by
  rcases run with ⟨v, outputs, permits, db, start, transaction, fk, triggers⟩
  cases outputs with
  | nil => cases v <;> exact (by decide : TestOutcome.fails ≠ .undecided)
  | cons out rest =>
    cases rest with
    | nil =>
      cases v with
      | none => exact (by decide : TestOutcome.fails ≠ .undecided)
      | some _ => exact Output.testResult_exact permits property out (listed out (by simp))
    | cons _ _ => cases v <;> exact (by decide : TestOutcome.fails ≠ .undecided)

/-- Test {name}`Holds` in compiled code. The outcome proves row presence, refutes it,
or leaves it undecided. On listed runs {name}`Run.testResult_exact` excludes undecided. -/
abbrev Holds.test (q : Script) (db : Database) (query : q.isQuery = true := by check_query) :
    SufficientTest (Holds q db query) := (db.run q).testResult (·.toBag.card ≠ 0)

/-- Test {name}`Empty` in compiled code. An empty permitted sample leaves the claim
undecided. A nonempty sample refutes it. For listed runs use {name}`Run.testResult_exact`. -/
abbrev Empty.test (q : Script) (db : Database) (query : q.isQuery = true := by check_query) :
    SufficientTest (Empty q db query) := (db.run q).testResult (·.toBag.card = 0)

/-- Test {name}`Fails` in compiled code. Every output gives a definite answer, because
the error claim checks only the output tag and the result code. -/
abbrev Fails.test (q : Script) (db : Database) (query : q.isQuery = true := by check_query) :
    SufficientTest (Fails q db query) := SufficientTest.ofDecidable _

/-- For every query and database, {name}`Fails.test` gives a definite answer.
Proof sketch: use the decision of the error claim. -/
theorem Fails.test_exact (q : Script) (db : Database) (query : q.isQuery = true) :
    (Fails.test q db query).outcome ≠ .undecided := decided_exact _

end Belay.Sqlite
