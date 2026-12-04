import Belay.Sqlite.Model.Certificates.Step
import Belay.Sqlite.Model.Bags.NDOrder

set_option doc.verso true

/-!
# The certainty test of a step

A certainty test decides, for one input of the evaluator, that each valid choice shows the same
result. Then the meaning of the step has exactly one result: the result of the sample. A test can
be conservative: it can fail on an input on which each choice shows the same result. A test is
correct when its law holds, so the test of each step can have its own formula.
-/

namespace Belay.Sqlite.Model.Certificates

open Belay.Sqlite.Model.Bags

/-- A certainty test of the step {lit}`s`: a decision {lit}`test` with its law. A step without a
test uses {lit}`CertaintyTest.never`. -/
structure CertaintyTest {I C R S T : Type} (s : Step I C R S T) where
  /-- Whether each valid choice on an input shows the same result. -/
  test : I → Bool
  /-- For each input {lit}`l` on which {lit}`test` is true and all choices {lit}`c₁` and {lit}`c₂`
  that are valid on {lit}`l`: the runs with {lit}`c₁` and {lit}`c₂` show the same result. On an
  input on which {lit}`test` is false, the law requires nothing. -/
  same_result : ∀ l, test l = true → ∀ c₁ c₂, s.valid l c₁ = true → s.valid l c₂ = true →
    s.shown (s.stepWith l c₁) = s.shown (s.stepWith l c₂)

namespace CertaintyTest
variable {I C R S T : Type} {s : Step I C R S T}

/-- The test that is false on each input. It is correct for each step, and it never shows that a
result is certain. -/
def never (s : Step I C R S T) : CertaintyTest s where
  test _ := false
  same_result _ h := absurd h (by simp)

/-- The test that is true when the first or the second of two tests of one step is true. For
example, {lit}`callTest` joins with it a test of equal inputs and a test of a sum that stays in its
range. -/
def or (t₁ t₂ : CertaintyTest s) : CertaintyTest s where
  test l := t₁.test l || t₂.test l
  same_result l ht := by
    cases first : t₁.test l
    · exact t₂.same_result l (by simpa [first] using ht)
    · exact t₁.same_result l first

/-- The certainty test {lit}`t` with the decision {lit}`test` in its place, where {lit}`same` says
that {lit}`test` gives the value of the decision of {lit}`t` on each input. So the test of a step
can be a plain function, and the combinators of the tests give its law. -/
def withTest (t : CertaintyTest s) (test : I → Bool) (same : ∀ l, test l = t.test l) :
    CertaintyTest s where
  test := test
  same_result l ht := t.same_result l ((same l).symm.trans ht)

/-- For each certainty test {lit}`t`, decision {lit}`test` and proof {lit}`same`: the decision of
{name}`withTest` is {lit}`test`. Proof sketch: by definition. -/
@[simp] theorem withTest_test (t : CertaintyTest s) (test : I → Bool)
    (same : ∀ l, test l = t.test l) : (t.withTest test same).test = test := rfl

/-- For each lawful step {lit}`s`, certainty test {lit}`t` of {lit}`s` and input {lit}`l` on which
the test is true: the meaning of the form of {lit}`l` permits only the result that the sample of
{lit}`l` shows.
Proof sketch: each permitted result is shown by a valid choice (completeness), and the law of the
test gives the result of the default choice, which is valid. -/
theorem meaning_eq_sample (t : CertaintyTest s) (h : s.Lawful) {l : I} (ht : t.test l = true) :
    s.meaning (s.form l) = pure (s.shown (s.sample l)) := by
  refine ND.ext fun out => ⟨fun m => ?_, fun e => ?_⟩
  · obtain ⟨c, v, rfl⟩ := h.complete m
    exact t.same_result l ht c _ v (h.valid_default l)
  · rw [ND.pure_apply] at e
    exact e ▸ h.sample l

/-- For each lawful step {lit}`s`, certainty test {lit}`t` of {lit}`s` and input {lit}`l` on which
the test is true: the meaning of the form of {lit}`l` is certain ({name}`ND.Certain`). -/
theorem certain (t : CertaintyTest s) (h : s.Lawful) {l : I} (ht : t.test l = true) :
    ND.Certain (s.meaning (s.form l)) :=
  ⟨_, t.meaning_eq_sample h ht⟩

end CertaintyTest

end Belay.Sqlite.Model.Certificates
