import BelayRelational.Order.Laws

set_option doc.verso true

/-! Client checks for positions, pins, peer blocks and bounded demand. -/
namespace OrderClient
open Belay.Relational Belay.Relational.Order

/-- Ascending numeric order, with equality recognized as a tie. -/
def asc : Ranking Nat := ⟨Nat.le,Nat.le_total, Nat.le_trans⟩

/-- Use the built-in decision procedure for the ascending order. -/
instance : DecidableRel asc.le := fun x y => inferInstanceAs (Decidable (x ≤ y))

/-- The first coordinate defines peers, the second is a contribution. -/
abbrev Row := Nat × Nat

/-- Keep the physical tie breaker outside the peer comparison. -/
abbrev score := asc.onKey (@Prod.fst Nat Nat)

/-- Equality of scores classifies exactly the semantic peers. -/
theorem exactScore : Keys.Exact score.peers Prod.fst := by
  intro x y
  exact ⟨fun h => ⟨Nat.le_of_eq h,Nat.le_of_eq h.symm⟩, fun h => Nat.le_antisymm h.1 h.2⟩

/-- Two peers contribute 3 and 2. A later row contributes another 10. -/
def source := Family.ofList [(7,3),(7,2),(11,10)]

/-- Use the original enumeration to resolve ties. -/
def forward := realize score source source.occurrences (.refl _)

/-- Reverse the seed while keeping the ID-to-payload binding intact. -/
def backward := realize score source source.occurrences.reverse (List.reverse_perm _)

#guard forward.view.domain.ids == [0,1,2]
#guard backward.view.domain.ids == [1,0,2]
#guard (interval forward.view 0 1).rows == [(7,3)]
#guard (interval backward.view 0 1).rows == [(7,2)]

/-- A peer-aware observation sees both rows in either layout. -/
def total (r : Family Nat Row) :=
  ((interval r 0 (through score r.rows (7,3))).rows.map Prod.snd).sum

#guard total forward.view == 5 && total backward.view == 5
#guard before score backward.view.rows (11,10) == 2
#guard (forward.partition Prod.fst 7).view.domain.ids == [0,1]
#guard (backward.partition Prod.fst 7).view.domain.ids == [1,0]

/-- A pinned head rules out one otherwise sorted realization. -/
example (ids : List Nat) (hids : ids = [1,0,2]) : ¬ BelayFoundations.Order.Pinned [⟨0,0⟩] ids := by
  subst ids
  intro h
  have e := h ⟨0,0⟩ (by simp)
  exact (by decide : [1,0,2][0]? ≠ some 0) e

/- A repeated payload still has two different source occurrences. -/
#guard (let r := Family.ofList [7,7]
        (realize asc r r.occurrences.reverse (List.reverse_perm _)).view.domain.ids == [1,0])

/-- A smaller first key gives a known forward order. -/
example : rankTwo asc 2 7 = .known false := rfl
/-- A larger first key gives a known reverse order. -/
example : rankTwo asc 7 2 = .known true := rfl
/-- Ties defer order even when payloads differ. -/
example : rankTwo score (7,3) (7,2) = .pending id := rfl
/-- Slice clips reversed and oversized bounds. -/
example : slice [1,2,3] 2 1 = [] ∧ slice [1,2,3] 1 9 = [2,3] := by decide
/-- A positive upper bound cannot create a row on empty input. -/
example : slice ([] : List Nat) 0 3 = [] := rfl

/-- A rejected leading null defeats an unconditional early cutoff. -/
example : let xs := [none, some 1]
          (xs.take 1).filter Option.isSome ≠ (xs.filter Option.isSome).take 1 := by decide

/-- Partial-order incomparability need not be transitive. -/
def edge : BelayFoundations.Order.Strict Nat where
  lt i j := i == 0 && j == 2
  irrefl i := by simp; omega
  trans := by intro i j k; simp; omega

/-- Incomparability in this strict order cannot define peer classes. -/
example : ¬ edge.lt 0 1 ∧ ¬ edge.lt 1 0 ∧ ¬ edge.lt 1 2 ∧ ¬ edge.lt 2 1 ∧
    edge.lt 0 2 := by decide

end OrderClient
