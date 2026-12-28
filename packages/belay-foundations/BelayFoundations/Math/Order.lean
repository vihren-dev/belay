set_option doc.verso true

/-! Constrain the order of occurrences by precedence and fixed positions.
Distinct identities keep equal values separate under permutations. -/

namespace BelayFoundations

/-- Distinguish repeated values by giving each occurrence a stable identity.
For example, use the original position as identity before a shuffle. -/
structure Occurrence (I A : Type) where
  /-- Identity retained across permutations. -/
  key : I
  /-- Payload, which may coincide with another occurrence's payload. -/
  value : A
  deriving DecidableEq, Repr

namespace Order
variable {I A : Type}

/-- Strict partial order on identities. Use the constantly false relation for no constraints. -/
structure Strict (I : Type) where
  /-- True exactly for required precedences, including indirect ones. -/
  lt : I → I → Bool
  /-- No identity precedes itself. -/
  irrefl : ∀ i, lt i i = false
  /-- For any three identities, two successive precedences imply the outer one. -/
  trans : ∀ {i j k}, lt i j → lt j k → lt i k

/-- Leave every pair incomparable. -/
def free : Strict I := ⟨fun _ _ => false, fun _ => rfl, by simp⟩

/-- In every strict partial order, if one identity precedes another,
the reverse edge is impossible. A reverse edge would give a self-loop. -/
theorem asymmetric (p : Strict I) {i j : I} (h : p.lt i j) : ¬ p.lt j i := by
  intro e
  have bad := p.trans h e
  simp [p.irrefl] at bad

/-- No later identity is required to precede an earlier one. -/
def Respects (p : Strict I) (xs : List I) := xs.Pairwise fun i j => ¬ p.lt j i

/-- A fixed zero-based position for an occurrence. An empty list leaves every position open. -/
structure Pin (I : Type) where
  /-- Position in the final enumeration. -/
  index : Nat
  /-- Required identity at that position. -/
  key : I

/-- Every pin must be in bounds and point to its prescribed identity. -/
def Pinned (pins : List (Pin I)) (xs : List I) :=
  ∀ pin ∈ pins, xs[pin.index]? = some pin.key

/-- Valid orders use every identity once, preserve all precedences and satisfy every pin. -/
def Legal (ids : List I) (p : Strict I) (pins : List (Pin I)) (xs : List I) :=
  ids.Nodup ∧ xs.Perm ids ∧ Respects p xs ∧ Pinned pins xs

/-- Every pair of pins on the same position in a satisfying order must name the same identity. -/
theorem pin_unique {pins : List (Pin I)} {xs : List I} (h : Pinned pins xs)
    {i : Nat} {a b : I} (ha : ⟨i,a⟩ ∈ pins) (hb : ⟨i,b⟩ ∈ pins) : a = b :=
  Option.some.inj ((h _ ha).symm.trans (h _ hb))

/-- For any precedence-respecting list, filtering preserves every surviving precedence.
Positions can change, so this says nothing about pins. -/
theorem filtered {p : Strict I} {xs : List I} (h : Respects p xs) (keep : I → Bool) :
    Respects p (xs.filter keep) := List.Pairwise.filter keep h

/-- Every permutation of occurrences induces a permutation of their payloads,
including repetitions. -/
theorem values {xs ys : List (Occurrence I A)} (h : xs.Perm ys) :
    (xs.map Occurrence.value).Perm (ys.map Occurrence.value) := h.map _

/-! For example {lean}`Legal [1,2] free [⟨0,2⟩] [2,1]` allows a swap and pins the new head. -/
end Order
end BelayFoundations
