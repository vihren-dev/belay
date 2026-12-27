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

namespace Belay.Core.Symbolic.Representatives

variable {A B S T : Type} {wantedA : A} {wantedB : B} {full : ND (A × S)}

/-- For every selection satisfying {name}`Representatives`, injective
reply encoding and
arbitrary successor map, suppose that every reply encoding to the new
request equals the old request. Then the mapped selection represents
the mapped executions for the new request. The new request may be
outside the image and distinct successors may map to the same value.

Proof sketch: lift soundness with the original pair. For a match,
recover the required input reply and keep its specific successor.
For diversity, injectivity keeps two selected replies distinct. -/
theorem map {small : ND (A × S)} (h : Representatives wantedA small full)
    (f : A → B) (g : S → T) (inj : Function.Injective f)
    (reflect : ∀ a, f a = wantedB → a = wantedA) :
    Representatives wantedB ((fun p : A × S => (f p.1, g p.2)) <$> small)
      ((fun p : A × S => (f p.1, g p.2)) <$> full) := by
  constructor
  · rintro p ⟨q, selected, eq⟩
    exact ⟨q, h.sound _ selected, eq⟩
  · rintro t ⟨⟨a, s⟩, seen, eq⟩
    have old := reflect a (Prod.mk.inj eq.symm).1
    subst a
    exact ⟨(wantedA, s), h.matching s seen, eq⟩
  · rintro b ⟨t, ⟨a, s⟩, seen, eq⟩
    have reply : b = f a := (Prod.mk.inj eq).1
    subst b
    rcases h.diverse a ⟨s, seen⟩ with ⟨u, hit⟩ | ⟨x, y, ⟨u, left⟩, ⟨v, right⟩, ne⟩
    · exact .inl ⟨g u, (a, u), hit, rfl⟩
    · exact .inr ⟨f x, f y, ⟨g u, (x, u), left, rfl⟩, ⟨g v, (y, v), right, rfl⟩,
        fun same => ne (inj same)⟩

/-- For every list satisfying {name}`Representatives`, injective reply
encoding and arbitrary successor map, assume each reply encoding to
the new request equals the old request. Mapping the list of
pairs then represents the mapped executions as in
{name}`map`. The list may be empty or contain duplicate pairs.

Proof sketch: membership in the mapped list is precisely membership
in the image of the original list predicate. Apply {name}`map`. -/
theorem map_list {xs : List (A × S)}
    (h : Representatives wantedA (fun p => p ∈ xs) full)
    (f : A → B) (g : S → T) (inj : Function.Injective f)
    (reflect : ∀ a, f a = wantedB → a = wantedA) :
    Representatives wantedB (fun p => p ∈ xs.map fun z => (f z.1, g z.2))
      ((fun p : A × S => (f p.1, g p.2)) <$> full) := by
  let members : ND (A × S) := fun p => p ∈ xs
  have eq : ((fun p => (f p.1, g p.2)) <$> members) =
      (fun p => p ∈ xs.map fun z => (f z.1, g z.2)) := by
    apply ND.ext
    intro p
    rw [ND.map_apply, List.mem_map]
    exact exists_congr fun z => and_congr_right fun _ => eq_comm
  have mapped := h.map f g inj reflect
  rw [← eq]
  exact mapped

end Belay.Core.Symbolic.Representatives
