module

public import Belay.Core.Symbolic.Evidence

public section

set_option doc.verso true

/-! States after a recorded prefix are a mathematical parameter.
A retained frontier is a lower bound. Keeping that direction separate
from coverage prevents an empty partial search from excluding a reply. -/

namespace Belay.Core.Symbolic

variable {E S A : Type}

/-- For every completion and state, retained membership implies
membership in the original history. Coverage also requires the converse.
With an empty completion or state type both requirements are vacuous.
An empty retained set imposes no forward condition. Without coverage
there is no reverse condition. -/
structure History (original : E → ND S) (kept : ND S) (covered : Bool) : Prop where
  /-- For every completion and state, retention implies original membership.
  Empty retained sets and empty completion types impose no condition. -/
  sound : ∀ i, kept ≤ original i
  /-- When covered, every state possible under any completion is retained.
  Without coverage, with an empty completion type or with no possible
  states this requires nothing. -/
  full : covered = true → ∀ i, original i ≤ kept

namespace History

variable {original : E → ND S} {kept : ND S} {covered : Bool}

/-- Any complete initial set shared by all completions establishes
the invariant. Proof sketch: both inclusions are reflexive. -/
theorem start (initial : ND S) : History (fun _ : E => initial) initial true :=
  ⟨fun _ _ h => h, fun _ _ _ h => h⟩

/-- For every map from another completion type, {name}`History` holds
after precomposition with the map. An empty domain imposes no condition.
Proof sketch: specialize both inclusions along the map. -/
theorem restrict {D : Type} (h : History original kept covered) (f : D → E) :
    History (fun i => original (f i)) kept covered :=
  ⟨fun i => h.sound (f i), fun ok i => h.full ok (f i)⟩

/-- Compose a history with a possibly state-dependent search. On every
retained input the search must preserve witnesses for every completion
and cover all results when its step flag is true. The composed search
preserves witnesses and is complete if both flags hold. No assumption
is needed for discarded states.

Proof sketch: keep the same intermediate state in both directions.
For completeness, first recover its retained membership from incoming
coverage, then use step coverage at that state. -/
theorem bind (h : History original kept covered) {step : E → S → ND A}
    {found : S → ND A} {complete : Bool}
    (localStep : ∀ s, kept s → History (fun i => step i s) (found s) complete) :
    History (fun i => original i >>= step i) (kept >>= found) (covered && complete) := by
  constructor
  · rintro i x ⟨s, hs, result⟩
    exact ⟨s, h.sound i _ hs, (localStep s hs).sound i _ result⟩
  · rintro both i x ⟨s, hs, result⟩
    obtain ⟨prior, current⟩ := Bool.and_eq_true_iff.mp both
    have mem := h.full prior i _ hs
    exact ⟨s, mem, (localStep s mem).full current i _ result⟩

/-- The possible replies before applying any observation filter. -/
@[expose] def replies (runs : ND (A × S)) : ND A := fun a => ∃ s, runs (a, s)

/-- Keep a successor only with the very reply that produced it. -/
@[expose] def matching (runs : ND (A × S)) (wanted : A) : ND S :=
  fun s => runs (wanted, s)

/-- Given {name}`History` for the incoming prefix, assume that at each
retained input both the projected {name}`replies` and {name}`matching`
successors satisfy {name}`History` with their respective coverage flags.
For every completion this requires all selected witnesses to be genuine,
even with false flags. True flags additionally require reverse inclusion.
For any requested value the following hold.

* Unfiltered replies satisfy the history invariant with incoming and
  observation coverage conjoined.
* Successors paired with the requested reply satisfy the invariant with
  incoming and successor coverage conjoined.

Both use {name}`Coverage.after`. Empty completion types impose no conditions.
Proof sketch: specialize {name}`bind` to each projection separately. -/
theorem advance {T : Type} (h : History original kept covered)
    {step : E → S → ND (A × T)} {found : S → ND (A × T)}
    (wanted : A) (coverage : Coverage)
    (outputs : ∀ s, kept s →
      History (fun i => replies (step i s)) (replies (found s)) coverage.observations)
    (states : ∀ s, kept s → History (fun i => matching (step i s) wanted)
      (matching (found s) wanted) coverage.successors) :
    History (fun i => original i >>= fun s => replies (step i s))
      (kept >>= fun s => replies (found s)) (coverage.after covered).observations ∧
    History (fun i => original i >>= fun s => matching (step i s) wanted)
      (kept >>= fun s => matching (found s) wanted) (coverage.after covered).successors :=
  ⟨h.bind outputs, h.bind states⟩

/-- Assume {name}`Nonempty` for the completion type, {name}`History`
for the retained observations with the observation flag and
{name}`Evidence.Describes` for the requested value and retained set.
Then {name}`Evidence.Valid` holds for the original observations at every
completion. The successor flag is arbitrary. A false observation flag
requires no reverse inclusion.
Proof sketch: use the same seen set and the two history inclusions. -/
theorem valid {possible : E → ND A} {seen : ND A} {coverage : Coverage}
    {e : Evidence A} {wanted : A}
    (h : History possible seen coverage.observations) (inputs : Nonempty E)
    (summary : e.Describes wanted seen) : e.Valid wanted coverage possible :=
  ⟨inputs, seen, summary, h.sound, h.full⟩

end History
end Belay.Core.Symbolic
