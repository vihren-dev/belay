import Belay.Sqlite.Model.Certificates.Certainty

set_option doc.verso true

/-!
# A step with the results of another step

Two steps can have the same meaning and show the same results for their valid choices, but have
different choice types and different checks of a choice. For example, the step of an aggregate
call takes the choice type of the certificate of the evaluator, and a step of the same meaning
from the combinators takes an arrangement. {lit}`Step.SameResults s' s` says that each valid
choice of one step shows a result that a valid choice of the other step shows. Then the law and
each certainty test of {lit}`s` carry over to {lit}`s'` ({lit}`Step.lawful_of_sameResults`,
{lit}`CertaintyTest.ofSameResults`). Unlike {lit}`Step.transport` ({lit}`Transport.lean`), the
step {lit}`s'` keeps its own check of a choice and its own evaluator.
-/

namespace Belay.Sqlite.Model.Certificates

open Belay.Sqlite.Model.Bags

variable {I C D R R' S S' T : Type}

namespace Step

/-- The conditions under which the step {lit}`s'` permits the results of the step {lit}`s`. Each
field is one proposition. -/
structure SameResults (s' : Step I D R' S' T) (s : Step I C R S T) : Prop where
  /-- For each input {lit}`l`: the meaning of {lit}`s'` on its form of {lit}`l` is the meaning of
  {lit}`s` on its form of {lit}`l`. -/
  meaning_eq : ∀ l, s'.meaning (s'.form l) = s.meaning (s.form l)
  /-- For each input {lit}`l` and each choice {lit}`d` that is valid for {lit}`s'` on {lit}`l`: a
  choice {lit}`c` exists that is valid for {lit}`s` on {lit}`l`, whose run shows the result of the
  run of {lit}`d`. -/
  sound : ∀ l d, s'.valid l d = true →
    ∃ c, s.valid l c = true ∧ s'.shown (s'.stepWith l d) = s.shown (s.stepWith l c)
  /-- For each input {lit}`l` and each choice {lit}`c` that is valid for {lit}`s` on {lit}`l`: a
  choice {lit}`d` exists that is valid for {lit}`s'` on {lit}`l`, whose run shows the result of the
  run of {lit}`c`. -/
  covers : ∀ l c, s.valid l c = true →
    ∃ d, s'.valid l d = true ∧ s'.shown (s'.stepWith l d) = s.shown (s.stepWith l c)
  /-- For each input {lit}`l`: the default choice of {lit}`s'` is valid on {lit}`l`. -/
  valid_default : ∀ l, s'.valid l (s'.default l) = true

/-- For each lawful step {lit}`s` and each step {lit}`s'` that meets the conditions
{name}`SameResults` with {lit}`s`: {lit}`s'` is lawful. Other proofs use it for each step whose
choice type is the type of a certificate. Proof sketch: the meanings agree on the forms; a result
of a valid choice of one step is a result of a valid choice of the other step, in both
directions, so the law of {lit}`s` gives the law of {lit}`s'`. -/
theorem lawful_of_sameResults {s' : Step I D R' S' T} {s : Step I C R S T} (h : s.Lawful)
    (same : SameResults s' s) : s'.Lawful := by
  refine ⟨fun l out => ?_, same.valid_default⟩
  rw [same.meaning_eq, h.meaning_iff]
  constructor
  · rintro ⟨c, v, rfl⟩
    obtain ⟨d, vd, e⟩ := same.covers l c v
    exact ⟨d, vd, e.symm⟩
  · rintro ⟨d, vd, rfl⟩
    obtain ⟨c, v, e⟩ := same.sound l d vd
    exact ⟨c, v, e⟩

end Step

/-- The certainty test {lit}`t` of {lit}`s` is a certainty test of each step {lit}`s'` that meets
the conditions {name}`Step.SameResults` with {lit}`s`: each valid choice of {lit}`s'` shows the
result of a valid choice of {lit}`s`, and on an input on which {lit}`t` is true these results are
equal. -/
def CertaintyTest.ofSameResults {s' : Step I D R' S' T} {s : Step I C R S T}
    (t : CertaintyTest s) (same : Step.SameResults s' s) : CertaintyTest s' where
  test := t.test
  same_result l ht d₁ d₂ v₁ v₂ := by
    obtain ⟨c₁, w₁, e₁⟩ := same.sound l d₁ v₁
    obtain ⟨c₂, w₂, e₂⟩ := same.sound l d₂ v₂
    rw [e₁, e₂]
    exact t.same_result l ht c₁ c₂ w₁ w₂

end Belay.Sqlite.Model.Certificates
