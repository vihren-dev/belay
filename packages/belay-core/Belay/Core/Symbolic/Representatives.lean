module

public import Belay.Core.Symbolic.Selection

public section

set_option doc.verso true

/-! A ranked result can permit many orders. For a fixed observation,
two different orders and all matching states can suffice to decide
the same questions as full enumeration. -/

namespace Belay.Core.Symbolic

variable {A S I : Type}

/-- A subset of executions sufficient for checking a given reply.
Preserve every compatible successor and represent any omitted reply
by two different replies. For example, a permutation group can supply
a sample, a different order and the recorded order if it is permitted. -/
structure Representatives (wanted : A) (small full : ND (A × S)) : Prop where
  /-- All selected executions are genuine. -/
  sound : small ≤ full
  /-- Every execution with the wanted reply remains selected. -/
  matching : ∀ s, full (wanted, s) → small (wanted, s)
  /-- Each possible observation is either selected or the selected
  replies already contain two distinct observations. -/
  diverse : ∀ a, History.replies full a → History.replies small a ∨
    ∃ b c, History.replies small b ∧ History.replies small c ∧ b ≠ c

namespace Representatives

variable {wanted : A} {small full : ND (A × S)}

/-- Every set of executions represents itself for every requested
reply, including the empty set. Proof sketch: use direct inclusion. -/
theorem refl (wanted : A) (runs : ND (A × S)) : Representatives wanted runs runs :=
  ⟨ND.le_refl _, fun _ h => h, fun _ h => .inl h⟩

/-- If each input in a set has sufficient representatives, taking the
union of the selected executions represents the union of the full sets
for the same reply. No condition is imposed outside the input set.
Proof sketch: use the input witnessing each membership for both the
selected execution and any two witnesses of diversity. -/
theorem bind (inputs : ND I) {selected runs : I → ND (A × S)}
    (each : ∀ i, inputs i → Representatives wanted (selected i) (runs i)) :
    Representatives wanted (inputs >>= selected) (inputs >>= runs) := by
  constructor
  · rintro p ⟨i, hi, pair⟩
    exact ⟨i, hi, (each i hi).sound p pair⟩
  · rintro s ⟨i, hi, pair⟩
    exact ⟨i, hi, (each i hi).matching s pair⟩
  · rintro a ⟨s, i, hi, pair⟩
    rcases (each i hi).diverse a ⟨s, pair⟩ with ⟨t, seen⟩ | ⟨b, c, ⟨u, hb⟩, ⟨v, hc⟩, ne⟩
    · exact .inl ⟨t, i, hi, seen⟩
    · exact .inr ⟨b, c, ⟨u, i, hi, hb⟩, ⟨v, i, hi, hc⟩, ne⟩

/-- If the chosen pairs satisfy {name}`Representatives` for the full
set and recording, evidence describing the selected replies describes the
full replies for the same recording.
Proof sketch: preserve the match using both inclusions at the requested
answer. A missing reply requires two selected witnesses, impossible
for an empty or singleton summary. Multiple witnesses remain valid by
inclusion. -/
theorem describes (h : Representatives wanted small full) {e : Evidence A}
    (seen : e.Describes wanted (History.replies small)) :
    e.Describes wanted (History.replies full) := by
  have lift : ∀ a, History.replies small a → History.replies full a := by
    rintro a ⟨s, pair⟩
    exact ⟨s, h.sound _ pair⟩
  constructor
  · rw [seen.1]
    exact ⟨lift _, fun ⟨s, pair⟩ => ⟨s, h.matching s pair⟩⟩
  have prior := seen.2
  cases shape : e.replies with
  | none =>
    rw [shape] at prior
    intro a ha
    rcases h.diverse a ha with hit | ⟨b, _, left, _⟩
    · exact prior a hit
    · exact prior b left
  | one x =>
    rw [shape] at prior
    intro a
    refine ⟨fun ha => ?_, fun eq => lift a ((prior a).mpr eq)⟩
    rcases h.diverse a ha with hit | ⟨b, c, left, right, ne⟩
    · exact (prior a).mp hit
    · exact False.elim (ne (((prior b).mp left).trans ((prior c).mp right).symm))
  | multiple a b =>
    rw [shape] at prior
    exact ⟨lift a prior.1, lift b prior.2.1, prior.2.2⟩

/-- For every sufficient subset, a correct selection for that subset
is correct for the full execution set, including when a retention limit
was hit. Proof sketch: use {name}`describes` for the summary, then both
inclusions at the requested reply for retained states. -/
theorem correct (h : Representatives wanted small full) {acc : Selection A S}
    (selected : acc.Correct wanted small) : acc.Correct wanted full :=
  ⟨h.describes selected.observed, fun s mem => h.sound _ (selected.sound s mem),
    fun ok s pair => selected.full ok s (h.matching s pair)⟩

end Representatives
end Belay.Core.Symbolic
