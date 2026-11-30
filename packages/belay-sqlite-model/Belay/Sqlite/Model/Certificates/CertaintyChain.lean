import Belay.Sqlite.Model.Certificates.Certainty
import Belay.Sqlite.Model.Certificates.Once

set_option doc.verso true

/-!
# Certainty tests of a chain and of a choice made once

The test of a chain is true when the test of the first step is true on the input, and the test of
the second step is true on the sample run of the first step. All valid choices of the first step
show the result of its sample, so by the link of the chain each of their runs has the form of the
sample run. The test of the second step on the sample run shows that its meaning on that form has
one result, and its law puts the result of each valid choice on each run of that form in this
meaning. So the test on the sample run also covers the other runs, although the test itself can
give another value on another run of the same form. This needs the law of the second step, the
link of the chain, and that the default choice of the first step is valid. A choice made once
({name}`Belay.Sqlite.Model.Certificates.Step.once`) is a chain, so its test follows.
-/

namespace Belay.Sqlite.Model.Certificates

open Belay.Sqlite.Model.Bags

namespace CertaintyTest
variable {I C C₀ C₁ C₂ R R₀ R₁ R₂ S T T₀ T₁ T₂ : Type}

/-- For each certainty test {lit}`t₁` of {lit}`s₁` and {lit}`t₂` of a lawful {lit}`s₂`, where the
link of the chain holds and the default choices of {lit}`s₁` are valid, each input {lit}`l` on
which {lit}`t₁` is true and {lit}`t₂` is true on the sample run of {lit}`s₁`, and each valid choice
{lit}`c` of the chain on {lit}`l`: the run of the chain with {lit}`c` shows the result of the run of
{lit}`s₂` with its default choice on the sample run of {lit}`s₁`.
Proof sketch: the first run shows the result of the sample of {lit}`s₁`, so it has the form of
the sample run; the meaning of {lit}`s₂` on that form has one result, and it permits the result of
the second run. -/
private theorem chain_shown {s₁ : Step I C₁ R₁ S T₁} {s₂ : Step R₁ C₂ R₂ T₁ T₂}
    (t₁ : CertaintyTest s₁) (t₂ : CertaintyTest s₂)
    (default₁ : ∀ l, s₁.valid l (s₁.default l) = true)
    (h₂ : s₂.Lawful) (links : ∀ r, s₂.form r = s₁.shown r) {l : I}
    (ht : (t₁.test l && t₂.test (s₁.sample l)) = true) {c : C₁ × C₂}
    (v : (s₁.chain s₂).valid l c = true) :
    (s₁.chain s₂).shown ((s₁.chain s₂).stepWith l c) = s₂.shown (s₂.sample (s₁.sample l)) := by
  simp only [Bool.and_eq_true] at ht
  simp only [Step.chain, Bool.and_eq_true] at v ⊢
  have same_form : s₂.form (s₁.stepWith l c.1) = s₂.form (s₁.sample l) := by
    rw [links, links, t₁.same_result l ht.1 _ _ v.1 (default₁ l)]; rfl
  have m := h₂.sound v.2
  rw [same_form, t₂.meaning_eq_sample h₂ ht.2, ND.pure_apply] at m
  exact m

/-- The certainty test of the chain of {lit}`s₁` and {lit}`s₂`: true on an input {lit}`l` when
{lit}`t₁` is true on {lit}`l` and {lit}`t₂` is true on the sample run of {lit}`s₁` on {lit}`l`. Its
law needs that the default choices of {lit}`s₁` are valid, that {lit}`s₂` is lawful, and the link of
the chain: for each run {lit}`r` of {lit}`s₁`, the form of {lit}`r` for {lit}`s₂` is the result that
{lit}`r` shows. The law of {lit}`s₁` is not needed. -/
def chain {s₁ : Step I C₁ R₁ S T₁} {s₂ : Step R₁ C₂ R₂ T₁ T₂} (t₁ : CertaintyTest s₁)
    (t₂ : CertaintyTest s₂) (default₁ : ∀ l, s₁.valid l (s₁.default l) = true) (h₂ : s₂.Lawful)
    (links : ∀ r, s₂.form r = s₁.shown r) : CertaintyTest (s₁.chain s₂) where
  test l := t₁.test l && t₂.test (s₁.sample l)
  same_result _ ht _ _ v₁ v₂ := by
    rw [chain_shown t₁ t₂ default₁ h₂ links ht v₁, chain_shown t₁ t₂ default₁ h₂ links ht v₂]

/-- The certainty test {lit}`t₀` of {lit}`s₀` is a certainty test of {lit}`s₀` that keeps its
input ({name}`Step.keepInput`): the kept input is the same for each choice. -/
def keepInput {s₀ : Step I C₀ R₀ S T₀} (t₀ : CertaintyTest s₀) : CertaintyTest s₀.keepInput where
  test := t₀.test
  same_result l ht c₁ c₂ v₁ v₂ :=
    Prod.ext rfl (t₀.same_result l ht c₁ c₂ v₁ v₂)

/-- The certainty test of the block that reads a chosen value ({name}`Step.readBlock`): true on the
pair of an input {lit}`l` and a run {lit}`r₀` when the test of {lit}`block r₀` is true on {lit}`l`.
Its law needs that each step of the block shows its runs as {lit}`shown` does. -/
def readBlock {s₀ : Step I C₀ R₀ S T₀} {shown : R → T} {meaningAt : T₀ → S → ND T}
    {block : R₀ → Step I C R S T} (tests : ∀ r₀, CertaintyTest (block r₀))
    (shown_eq : ∀ r₀ r, (block r₀).shown r = shown r) :
    CertaintyTest (Step.readBlock s₀ shown meaningAt block) where
  test p := (tests p.2).test p.1
  same_result p ht c₁ c₂ v₁ v₂ := by
    show shown _ = shown _
    rw [← shown_eq p.2, ← shown_eq p.2]
    exact (tests p.2).same_result p.1 ht c₁ c₂ v₁ v₂

/-- The certainty test of {name}`Step.once`: true on an input {lit}`l` when {lit}`t₀` is true on
{lit}`l` and the test of the block of the sample run of {lit}`s₀` is true on {lit}`l`. Its law needs
that the default choices of {lit}`s₀` are valid and that the block meets the conditions
{name}`Step.BlockLawful`. -/
def once {s₀ : Step I C₀ R₀ S T₀} {shown : R → T} {meaningAt : T₀ → S → ND T}
    {block : R₀ → Step I C R S T} (t₀ : CertaintyTest s₀) (tests : ∀ r₀, CertaintyTest (block r₀))
    (default₀ : ∀ l, s₀.valid l (s₀.default l) = true)
    (h : Step.BlockLawful s₀ shown meaningAt block) :
    CertaintyTest (Step.once s₀ shown meaningAt block) :=
  t₀.keepInput.chain (readBlock tests h.shown_eq) default₀ (Step.lawful_readBlock h) fun _ => rfl

/-- For each certainty test {lit}`t₀` of {lit}`s₀`, family {lit}`tests` of certainty tests of the
block, proof {lit}`default₀` that the default choices of {lit}`s₀` are valid, proof {lit}`h` of the
conditions {name}`Step.BlockLawful`, and input {lit}`l`: the test that {name}`once` builds from them
is true on {lit}`l` exactly when {lit}`t₀` is true on {lit}`l` and the test of the block of the
sample run of {lit}`s₀` is true on {lit}`l`. The theorem is about this test only, not about other
certainty tests of the same step. -/
theorem once_test {s₀ : Step I C₀ R₀ S T₀} {shown : R → T} {meaningAt : T₀ → S → ND T}
    {block : R₀ → Step I C R S T} (t₀ : CertaintyTest s₀) (tests : ∀ r₀, CertaintyTest (block r₀))
    (default₀ : ∀ l, s₀.valid l (s₀.default l) = true)
    (h : Step.BlockLawful s₀ shown meaningAt block) (l : I) :
    (once t₀ tests default₀ h).test l = (t₀.test l && (tests (s₀.sample l)).test l) := rfl

end CertaintyTest

end Belay.Sqlite.Model.Certificates
