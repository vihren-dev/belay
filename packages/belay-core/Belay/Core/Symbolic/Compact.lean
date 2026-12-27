module

public import Belay.Core.Symbolic.Representatives

public section

set_option doc.verso true

/-! A retained slot may stand for many concrete states. Transport the
selection guarantee through that interpretation without enumerating it. -/

namespace Belay.Core.Symbolic.Selection

variable {E A C S : Type} {wanted : A} {acc : Selection A C} {runs : ND (A × C)}

/-- Interpret a pair by expanding only the state paired with its reply
so no answer acquires a successor from a different execution. -/
@[expose] def expand (decode : C → ND S) (pairs : ND (A × C)) : ND (A × S) :=
  fun p => ∃ c, pairs (p.1, c) ∧ decode c p.2

/-- Recover the matching states for the next operation, including all
unresolved alternatives within each slot. -/
@[expose] def denote (acc : Selection A C) (decode : C → ND S) : ND S :=
  fun s => ∃ c, c ∈ acc.retained ∧ decode c s

/-- For every relation {name}`runs` and interpretation, if every
returned slot denotes at least one state then {name}`History.replies`
is unchanged by {name}`expand`. This
requires no condition on slots outside the given pairs.
Proof sketch: use one witness per occurring slot in one direction
and forget the expansion in the other. -/
theorem replies_expand {decode : C → ND S}
    (live : ∀ a c, runs (a, c) → ∃ s, decode c s) :
    History.replies (expand decode runs) = History.replies runs := by
  funext a
  apply propext
  constructor
  · rintro ⟨_, c, hit, _⟩
    exact ⟨c, hit⟩
  · rintro ⟨c, hit⟩
    obtain ⟨s, hs⟩ := live a c hit
    exact ⟨s, c, hit, hs⟩

/-- Fix any {name}`Correct` selection for {name}`wanted` and {name}`runs`
with inhabited slots and an inhabited completion type. Assume
{name}`History` for expanded replies with {lit}`prior.observations`
and matching successors with {lit}`prior.successors`. Then

* The evidence satisfies {name}`Evidence.Valid` for {name}`wanted` and
  the original replies with {lit}`acc.coverage prior`. The seen set
  requires no witnesses if empty. Only {lit}`prior.observations`
  requires every original reply to occur in it.
* The retained {name}`denote` satisfies {name}`History` for all matching
  states. Empty retention needs no forward witnesses. Reverse inclusion
  requires both {lit}`prior.successors` and no dropped match. Empty
  original sets need no reverse witnesses in either conclusion.

Proof sketch: expansion preserves observations. Lift selection soundness
and completeness at the same slot and the same concrete state. -/
theorem Correct.compact {possible : E → ND (A × S)} {prior : Coverage}
    {decode : C → ND S} (h : Correct acc wanted runs) (inputs : Nonempty E)
    (live : ∀ a c, runs (a, c) → ∃ s, decode c s)
    (outputs : History (fun i => History.replies (possible i))
      (History.replies (expand decode runs)) prior.observations)
    (states : History (fun i => History.matching (possible i) wanted)
      (History.matching (expand decode runs) wanted) prior.successors) :
    acc.evidence.Valid wanted (acc.coverage prior) (fun i => History.replies (possible i)) ∧
    History (fun i => History.matching (possible i) wanted)
      (acc.denote decode) (acc.coverage prior).successors := by
  rw [replies_expand live] at outputs
  refine ⟨History.valid (coverage := acc.coverage prior) outputs inputs h.observed, ?_, ?_⟩
  · rintro i s ⟨c, hc, hs⟩
    exact states.sound i s ⟨c, h.sound c hc, hs⟩
  · intro ok i s possibleState
    simp [coverage] at ok
    obtain ⟨c, hit, hs⟩ := states.full ok.1 i s possibleState
    exact ⟨c, h.full ok.2 c hit, hs⟩

end Belay.Core.Symbolic.Selection
