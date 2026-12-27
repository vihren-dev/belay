module

public import Belay.Core.Symbolic.Exec
public import Belay.Core.Nondeterminism

public section

set_option doc.verso true

/-! Interpret a bounded answer summary against observations before
filtering. Keep the environment outside the choice of engine witness. -/

namespace Belay.Core.Symbolic

variable {A : Type}

/-- An empty summary means no observations. One value means precisely
that singleton. Two values must be distinct members, and any number of
further observations can be present. -/
@[expose] def Diversity.Describes (seen : ND A) : Diversity A → Prop
  | .none => ∀ x, ¬ seen x
  | .one a => ∀ x, seen x ↔ x = a
  | .multiple a b => seen a ∧ seen b ∧ a ≠ b

namespace Evidence

/-- For a fixed recorded value and set of seen replies, the match bit
is exact and {name}`Diversity.Describes` summarizes the same set. -/
@[expose] def Describes (e : Evidence A) (wanted : A) (seen : ND A) : Prop :=
  (e.matched = true ↔ seen wanted) ∧ e.replies.Describes seen

/-- Empty evidence describes the empty set for every recording.
Proof sketch: neither a match nor an observation exists. -/
theorem empty (wanted : A) : Describes {} wanted (fun _ => False) :=
  ⟨by simp, fun _ => id⟩

/-- For every recording and seen set described by the evidence, adding a
value by {name}`record` describes the union with its singleton. This includes
repeated values and a first match after two distinct observations.
Proof sketch: the match bit follows union. Split on the prior summary
and whether the new value equals the sole existing value. -/
theorem record_describes [DecidableEq A] {e : Evidence A} {wanted : A} {seen : ND A}
    (h : e.Describes wanted seen) (value : A) :
    (e.record wanted value).Describes wanted (fun x => seen x ∨ x = value) := by
  refine ⟨by simp [record, h.1], ?_⟩
  have prior := h.2
  cases shape : e.replies with
  | none =>
    rw [shape] at prior
    simp only [record, shape, Diversity.Describes]
    exact fun x => or_iff_right (prior x)
  | one a =>
    rw [shape] at prior
    simp only [record, shape]
    split
    · subst value
      exact fun x => by simp [prior x]
    · rename_i ne
      exact ⟨.inl ((prior a).mpr rfl), .inr rfl, ne⟩
  | multiple a b =>
    rw [shape] at prior
    simp only [record, shape, Diversity.Describes]
    exact ⟨.inl prior.1, .inl prior.2.1, prior.2.2⟩

/-- Relate a summary to every admissible completion of earlier inputs.
The completion type must be inhabited. There exists a seen set for which
{name}`Describes` relates the evidence to the recorded value {name}`wanted`.
Each completion has its own set
of possible replies. Every seen reply has a witness in each set, and
when observations are covered every set is contained in the seen replies.
Without observation coverage there is no upper bound on the possible
replies. Successor coverage imposes no condition on these verdicts. -/
structure Valid {E : Type} (e : Evidence A) (wanted : A) (coverage : Coverage)
    (possible : E → ND A) : Prop where
  /-- The type {name}`E` has at least one element. The caller chooses this
  type to represent completions consistent with the earlier history. -/
  inhabited : Nonempty E
  /-- Some seen set is described by the evidence, is included in every
  completion's replies and contains them all if observations are covered. -/
  justified : ∃ seen, e.Describes wanted seen ∧
    (∀ i x, seen x → possible i x) ∧
    (coverage.observations = true → ∀ i x, possible i x → seen x)

variable {E : Type} {e : Evidence A} {wanted : A} {coverage : Coverage} {possible : E → ND A}

/-- For every valid summary, a permitted verdict supplies the recorded
answer for every completion. The witness can vary by completion.
Proof sketch: the match bit gives a seen value and each completion
supports every seen value. -/
theorem Valid.permitted (h : e.Valid wanted coverage possible)
    (yes : e.conformance coverage = .permitted) : ∀ i, possible i wanted := by
  obtain ⟨_, summary, sound, _⟩ := h.justified
  have hit : e.matched = true := by
    unfold conformance at yes
    split at yes
    · assumption
    · split at yes <;> contradiction
  exact fun i => sound i _ (summary.1.mp hit)

/-- For every valid summary, a forbidden verdict excludes the recording
under every completion. Proof sketch: coverage would make any matching
answer seen, contradicting the match bit. -/
theorem Valid.forbidden (h : e.Valid wanted coverage possible)
    (no : e.conformance coverage = .forbidden) : ∀ i, ¬ possible i wanted := by
  obtain ⟨_, summary, _, full⟩ := h.justified
  unfold conformance at no
  split at no
  · contradiction
  · rename_i miss
    split at no
    · rename_i covered
      exact fun i found => miss (summary.1.mpr (full covered i _ found))
    · contradiction

/-- For every valid summary, a unique verdict gives one common singleton
across all completions, regardless of the recorded value.
Proof sketch: observation coverage supplies the reverse inclusion
for the singleton described by the summary. -/
theorem Valid.unique (h : e.Valid wanted coverage possible)
    (one : e.uniqueness coverage = .unique) :
    ∃ a, ∀ i x, possible i x ↔ x = a := by
  obtain ⟨_, summary, sound, full⟩ := h.justified
  have prior := summary.2
  cases shape : e.replies <;> simp [uniqueness, shape] at one
  rename_i a
  rw [shape] at prior
  exact ⟨a, fun i x => ⟨fun hx => (prior x).mp (full one i x hx),
    fun hx => sound i x ((prior x).mpr hx)⟩⟩

/-- For every valid summary, a multiple verdict gives two distinct
answers within every completion. Differences between completions
alone cannot witness multiplicity.
Proof sketch: both seen values are supported in each completion. -/
theorem Valid.multiple (h : e.Valid wanted coverage possible)
    (many : e.uniqueness coverage = .multiple) :
    ∀ i, ∃ a b, possible i a ∧ possible i b ∧ a ≠ b := by
  obtain ⟨_, summary, sound, _⟩ := h.justified
  have prior := summary.2
  cases shape : e.replies with
  | none => simp [uniqueness, shape] at many
  | one => cases hc : coverage.observations <;> simp [uniqueness, shape, hc] at many
  | multiple a b =>
    rw [shape] at prior
    exact fun i => ⟨a, b, sound i _ prior.1, sound i _ prior.2.1, prior.2.2⟩

end Evidence
end Belay.Core.Symbolic
