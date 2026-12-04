import Belay.Sqlite.Model.Certificates.Step

set_option doc.verso true

/-!
# The check with a certificate (Level 1)

{lit}`Step.checkWith` runs the evaluator of a step with a choice and compares the result with a
given result. When it is true, the meaning permits a result that compares the same as the given
result ({lit}`Step.checkWith_sound`). It is the primitive check: a finder only proposes choices
for it. The kernel can evaluate the check on concrete data with {lit}`decide +kernel`.

A run can fail. The function {lit}`fails` tells which runs fail, and the check rejects them. A run
type that holds a fault and a value keeps the law of the step exact; {lit}`fails` reads the fault.
A step whose runs never fail uses {lit}`fun _ => false`.
-/

namespace Belay.Sqlite.Model.Certificates

open Belay.Sqlite.Model.Bags

namespace Step
variable {I C R S T : Type}

/-- The result {lit}`out` is permitted on the input {lit}`l` under the comparison {lit}`same`: the
meaning of the form of {lit}`l` permits a result {lit}`out'` for which {lit}`same out' out` is true.
For example, {lit}`same` compares the canonical forms of two ranked results. -/
def Permitted (s : Step I C R S T) (same : T → T → Bool) (l : I) (out : T) : Prop :=
  ∃ out', s.meaning (s.form l) out' ∧ same out' out = true

/-- The check with the choice {lit}`c` of the result {lit}`out` on the input {lit}`l`: the choice is
valid on {lit}`l`, the run with {lit}`c` does not fail, and the result that the run shows
compares the same as {lit}`out`. -/
def checkWith (s : Step I C R S T) (fails : R → Bool) (same : T → T → Bool) (l : I) (c : C)
    (out : T) : Bool :=
  s.valid l c && !fails (s.stepWith l c) && same (s.shown (s.stepWith l c)) out

/-- For each lawful step {lit}`s`, functions {lit}`fails` and {lit}`same`, input {lit}`l`, choice
{lit}`c` and result {lit}`out`: if the check with {lit}`c` of {lit}`out` on {lit}`l` is true, then
{lit}`out` is permitted on {lit}`l` under {lit}`same` ({name}`Permitted`). The function {lit}`fails`
can be any function: the law needs nothing from it.
Proof sketch: the choice is valid, so the law of the step permits the result of its run. -/
theorem checkWith_sound {s : Step I C R S T} (h : s.Lawful) {fails : R → Bool}
    {same : T → T → Bool} {l : I} {c : C} {out : T}
    (check : s.checkWith fails same l c out = true) : s.Permitted same l out := by
  simp only [checkWith, Bool.and_eq_true] at check
  exact ⟨_, h.sound check.1.1, check.2⟩

/-- For each lawful step {lit}`s`, functions {lit}`fails` and {lit}`same`, input {lit}`l` and result
{lit}`out` such that
- {lit}`same` is true on each pair of equal results,
- the run with each choice that is valid on {lit}`l` does not fail, and
- the meaning of the form of {lit}`l` permits {lit}`out`:

a choice {lit}`c` exists for which the check of {lit}`out` on {lit}`l` is true. When a valid choice
fails, the theorem says nothing.
Proof sketch: the law of the step gives a valid choice whose run shows {lit}`out`. -/
theorem checkWith_complete {s : Step I C R S T} (h : s.Lawful) {fails : R → Bool}
    {same : T → T → Bool} (refl : ∀ t, same t t = true) {l : I}
    (noFailure : ∀ c, s.valid l c = true → fails (s.stepWith l c) = false) {out : T}
    (permitted : s.meaning (s.form l) out) : ∃ c, s.checkWith fails same l c out = true := by
  obtain ⟨c, v, rfl⟩ := h.complete permitted
  exact ⟨c, by simp [checkWith, v, noFailure c v, refl]⟩

end Step

end Belay.Sqlite.Model.Certificates
