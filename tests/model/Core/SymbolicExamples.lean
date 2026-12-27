import Belay.Core.Symbolic

set_option doc.verso true

/-! Test the two inclusion directions of Belay.Core.Representation
on a hidden bit. Only a pinned bit gives a unique point observation. -/

namespace SymbolicExamples

open Belay Belay.Core

/-- An empty pin permits either bit. -/
def bit : Representation (Option Bool) Bool :=
  ⟨fun pin b => pin = none ∨ pin = some b⟩

/-- Retain a compatible pin or reject the observation. -/
def pin (wanted : Bool) (start : Option Bool) : ND (Option Bool) :=
  fun result => bit.γ start wanted ∧ result = some wanted

/-- Fixing the bit intersects its denotation with the reported value.
Proof sketch: the only possible successor is the requested pin. -/
theorem restrict (wanted : Bool) : bit.Restricts (pin wanted) (· = wanted) := by
  intro start b
  rw [Representation.frontier, ND.bind_apply]
  simp [pin, bit]
  grind

/-- The identity on candidates implements the identity on concrete bits.
Proof sketch: a singleton union and an identity transition both simplify. -/
theorem unchanged : bit.Exact bit pure pure := by
  intro s
  simp [Representation.frontier]

example : bit.Exact bit (fun s => pure s >>= pure) (fun b => pure b >>= pure) :=
  unchanged.bind unchanged

/-- Picking false from an unpinned bit gives evidence only in one direction. -/
example : bit.γ (some false) ≤ bit.γ none ∧ ¬ bit.γ none ≤ bit.γ (some false) := by
  refine ⟨fun _ _ => Or.inl rfl, fun h => ?_⟩
  have wrong := h true (Or.inl rfl)
  simp [bit] at wrong

/-- Reading a revealed bit twice cannot change its value.
Proof sketch: use the general observation law for the identity view. -/
example (a b : Bool) : (pin a none >>= bit.γ) b ↔ b = a := by
  have observed : bit.Observes bit.γ id := by intro s; simp
  rw [(restrict a).observe observed]
  simp [bit]

/-- Opposite pins exclude every concrete result.
Proof sketch: compose both exact restrictions. -/
example (b : Bool) : ¬ bit.frontier (pin true none >>= pin false) b := by
  exact fun h => by
    obtain ⟨_, ht, hf⟩ := ((restrict true).bind (restrict false) none b).mp h
    simp [ht] at hf

end SymbolicExamples

namespace SymbolicExamples

open Belay Belay.Core Belay.Core.Symbolic

/-- Check the product and union on a pair of correlated bits. A component
sets both bits together. Regrouping must preserve that dependence. -/
private def joint (pin : Option Bool) (_ : Bool × Bool) : ND (Bool × Bool) :=
  fun result => result.1 = result.2 ∧ bit.γ pin result.1

/-- Check {name}`regroup` and {name}`denote` on two states with equal bits.
Proof sketch: the joint relation admits precisely the two diagonal pairs. -/
example (start : Bool × Bool) :
    denote joint [⟨start, [some false]⟩, ⟨start, [some true]⟩] =
      denote joint [⟨start, [none]⟩] := by
  apply regroup [] []
  intro a b
  cases b.1 <;> simp [joint, bit] <;> grind

/-- Check {name}`denote_iff` and {name}`product` exclude mixed pairs on the diagonal. -/
example (start : Bool × Bool) (x : Bool) : ¬ denote joint [⟨start, [none]⟩] (x, !x) := by
  rw [denote_iff]
  cases x <;> simp [product, ND.bind_apply, joint]

/- In collect a rejected probe consumes the only unit. The next answer stays unknown. -/
#guard (collect id [none, some true] 1).reason == .budget
#guard (collect id [none, some true] 1).evidence == []
#guard (collect id [none, some true] 2).evidence == [true]

#guard (collect id [none, some true] 2).reason == .exhausted

/-- Check {name}`foldAnswers` stops before the next answer and preserves unused work. -/
private def early := foldAnswers some (fun _ x => .stop x) [true, false] 3 false

#guard early.reason == .consumer
#guard early.evidence
#guard early.remaining == 2

end SymbolicExamples
