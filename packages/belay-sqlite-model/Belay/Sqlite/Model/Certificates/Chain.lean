import Belay.Sqlite.Model.Certificates.Step

set_option doc.verso true

/-!
# A chain of two steps

The second step reads the output of the first. In the meaning, the result of the first step is
the source of the second ({lit}`>>=`); in the evaluator, the run of the first step is the input of
the second. The choice of the chain is the pair of the two choices, and the second choice is
valid when it is valid on the run of the first.
-/

namespace Belay.Sqlite.Model.Certificates

open Belay.Sqlite.Model.Bags

namespace Step
variable {I C₁ C₂ R₁ R₂ S T₁ T₂ : Type}

/-- The chain of the steps {lit}`s₁` and then {lit}`s₂`: the meaning permits each result of
{lit}`s₂` on a result of {lit}`s₁`, and the evaluator runs {lit}`s₂` on the run of {lit}`s₁`. For
example, an arrangement of a group and then an aggregate that reads the arrangement. A fault of the
first run reaches the second step as part of its input, so a run type that holds a fault can keep
it. -/
def chain (s₁ : Step I C₁ R₁ S T₁) (s₂ : Step R₁ C₂ R₂ T₁ T₂) : Step I (C₁ × C₂) R₂ S T₂ where
  form := s₁.form
  shown := s₂.shown
  meaning a := s₁.meaning a >>= s₂.meaning
  valid l c := s₁.valid l c.1 && s₂.valid (s₁.stepWith l c.1) c.2
  default l := (s₁.default l, s₂.default (s₁.stepWith l (s₁.default l)))
  stepWith l c := s₂.stepWith (s₁.stepWith l c.1) c.2

/-- For all steps {lit}`s₁` and {lit}`s₂` such that
- {lit}`s₁` is lawful,
- {lit}`s₂` is lawful, and
- for each run {lit}`r` of {lit}`s₁`, the form of {lit}`r` as an input of {lit}`s₂` is the result
  that {lit}`r` shows as a run of {lit}`s₁`:

the chain of {lit}`s₁` and {lit}`s₂` is lawful.
Proof sketch: a result of the chain has a result of {lit}`s₁` between the steps. The law of
{lit}`s₁` gives a valid choice whose run shows it, so it is the form of that run, and the law of
{lit}`s₂` on that run gives the second choice. The converse reads the same steps backwards. -/
theorem lawful_chain {s₁ : Step I C₁ R₁ S T₁} {s₂ : Step R₁ C₂ R₂ T₁ T₂} (h₁ : s₁.Lawful)
    (h₂ : s₂.Lawful) (links : ∀ r, s₂.form r = s₁.shown r) : (s₁.chain s₂).Lawful := by
  refine ⟨fun l out => ⟨?_, ?_⟩, fun l => ?_⟩
  · rintro ⟨mid, hmid, hout⟩
    obtain ⟨c₁, v₁, rfl⟩ := h₁.complete hmid
    rw [← links] at hout
    obtain ⟨c₂, v₂, rfl⟩ := h₂.complete hout
    exact ⟨(c₁, c₂), by simp [chain, v₁, v₂], rfl⟩
  · rintro ⟨⟨c₁, c₂⟩, v, rfl⟩
    obtain ⟨v₁, v₂⟩ := Bool.and_eq_true_iff.mp v
    refine ⟨_, h₁.sound v₁, ?_⟩
    rw [← links]
    exact h₂.sound v₂
  · simp [chain, h₁.valid_default, h₂.valid_default]

end Step

end Belay.Sqlite.Model.Certificates
