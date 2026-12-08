import Belay.Sqlite.Model.Certificates.Certainty

set_option doc.verso true

/-!
# A step with another type of choice

{lit}`Step.transport s into back` is the step {lit}`s` with choices of another type {lit}`D`. The
function {lit}`into` gives the choice of {lit}`s` that a choice of {lit}`D` stands for, and
{lit}`back` gives a choice of {lit}`D` for a choice of {lit}`s`. For example, a composed step has
nested pairs and lists of choices as its choice; a structure with a named field for each choice,
in which {lit}`none` stands for the default choice, is easier to write and to read. The meaning
does not change, and each choice of {lit}`D` runs as its image under {lit}`into`. A choice of
{lit}`s` that is no image of {lit}`into` has no choice of {lit}`D`. So, if {lit}`s` is lawful, the
new step is lawful exactly when each valid choice of {lit}`s` has a valid choice of {lit}`D` that
shows the same result, and the default choice of {lit}`D` stands for a valid choice
({lit}`Step.lawful_transport_iff`); for example, when {lit}`into` reverses {lit}`back` on the valid
choices ({lit}`Step.lawful_transport`).
-/

namespace Belay.Sqlite.Model.Certificates

open Belay.Sqlite.Model.Bags

variable {I C D R S T : Type}

namespace Step

/-- The step {lit}`s` with choices of the type {lit}`D`. A choice {lit}`d` on the input
{lit}`l` stands for the choice {lit}`into l d` of {lit}`s`: it is valid when that choice is valid,
and its run is the run of that choice. The default choice is {lit}`back l` of the default choice
of {lit}`s`. Both functions read the input, so a choice of {lit}`D` can stand for a choice that
depends on the input, such as the default choice. -/
def transport (s : Step I C R S T) (into : I → D → C) (back : I → C → D) : Step I D R S T where
  form := s.form
  shown := s.shown
  meaning := s.meaning
  valid l d := s.valid l (into l d)
  default l := back l (s.default l)
  stepWith l d := s.stepWith l (into l d)

/-- The conditions on {lit}`into` and {lit}`back` under which the transport of a lawful step is
lawful. Each field is one proposition. -/
structure TransportCovers (s : Step I C R S T) (into : I → D → C) (back : I → C → D) : Prop where
  /-- For each input {lit}`l` and each choice {lit}`c` that is valid on {lit}`l`: a choice
  {lit}`d` exists such that {lit}`into l d` is valid on {lit}`l` and its run shows the result of
  the run of {lit}`c`. -/
  covers : ∀ l c, s.valid l c = true →
    ∃ d, s.valid l (into l d) = true ∧ s.shown (s.stepWith l (into l d)) = s.shown (s.stepWith l c)
  /-- For each input {lit}`l`: the choice that {lit}`back l` gives for the default choice stands
  for a valid choice. -/
  valid_default : ∀ l, s.valid l (into l (back l (s.default l))) = true

/-- For each lawful step {lit}`s` and all functions {lit}`into` and {lit}`back`: the transport is
lawful if and only if {lit}`into` and {lit}`back` meet the conditions {name}`TransportCovers`.
Proof sketch: the transport has the meaning of {lit}`s`, and each of its valid choices stands for
a valid choice of {lit}`s`. So the law of {lit}`s` turns the law of the transport into the
condition that each valid choice of {lit}`s` is covered, and the validity of the default. -/
theorem lawful_transport_iff {s : Step I C R S T} (h : s.Lawful) (into : I → D → C)
    (back : I → C → D) : (s.transport into back).Lawful ↔ TransportCovers s into back := by
  constructor
  · intro ht
    refine ⟨fun l c v => ?_, ht.valid_default⟩
    obtain ⟨d, vd, e⟩ := ht.complete (h.sound v)
    exact ⟨d, vd, e.symm⟩
  · intro hc
    refine ⟨fun l out => ?_, hc.valid_default⟩
    show s.meaning (s.form l) out ↔ ∃ d, s.valid l (into l d) = true ∧ _
    rw [h.meaning_iff]
    constructor
    · rintro ⟨c, v, rfl⟩
      obtain ⟨d, vd, e⟩ := hc.covers l c v
      exact ⟨d, vd, e.symm⟩
    · rintro ⟨d, vd, rfl⟩
      exact ⟨_, vd, rfl⟩

/-- For each lawful step {lit}`s` and all functions {lit}`into` and {lit}`back` such that, for
each input {lit}`l` and each choice {lit}`c` that is valid on {lit}`l`, {lit}`into l (back l c)`
is {lit}`c`: the transport is lawful. Outside the valid choices, {lit}`into` and {lit}`back` can
be any functions; for example, {lit}`into` can map two choices to one.
Proof sketch: {name}`lawful_transport_iff`, with {lit}`back l c` as the choice that covers
{lit}`c`. -/
theorem lawful_transport {s : Step I C R S T} (h : s.Lawful) {into : I → D → C}
    {back : I → C → D} (inverse : ∀ l c, s.valid l c = true → into l (back l c) = c) :
    (s.transport into back).Lawful :=
  (lawful_transport_iff h into back).mpr
    ⟨fun l c v => ⟨back l c, by rw [inverse l c v]; exact v, by rw [inverse l c v]⟩,
      fun l => by rw [inverse l _ (h.valid_default l)]; exact h.valid_default l⟩

end Step

/-- The certainty test of {lit}`s` is a certainty test of each transport of {lit}`s`: a valid
choice of the transport stands for a valid choice of {lit}`s` with the same run. -/
def CertaintyTest.transport {s : Step I C R S T} (t : CertaintyTest s) (into : I → D → C)
    (back : I → C → D) : CertaintyTest (s.transport into back) where
  test := t.test
  same_result l ht d₁ d₂ v₁ v₂ := t.same_result l ht (into l d₁) (into l d₂) v₁ v₂

end Belay.Sqlite.Model.Certificates
