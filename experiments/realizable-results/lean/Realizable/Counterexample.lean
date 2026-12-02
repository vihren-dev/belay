import Realizable.Nested

/-!
# A slack source: an inner ORDER BY that the outer block forgets

`SELECT x FROM (SELECT x FROM t ORDER BY x)` over the rows `1, 2`. The meaning reads the inner
ranking as a bag (`Belay.Sqlite.Model.Bags.Ranked.toBag`), so it permits `[2, 1]`. The
composed evaluator sorts in the inner block, so it gives `[1, 2]` on every stored order. So
realizability fails: the model permits a result that no stored order of the table explains.
-/

namespace Belay.Experiments.Realizable

open Belay.Sqlite.Model.Bags

/-- The order `≤` of natural numbers as a `SortOrder`. -/
def natOrder : SortOrder Nat where
  le := Nat.ble
  total a b := by simp only [Bool.or_eq_true, Nat.ble_eq]; omega
  trans a b c := by simp only [Nat.ble_eq]; omega
  antisymm a b := by simp only [Nat.ble_eq]; omega

/-- The meaning of the query: the inner block orders by `≤`, the outer block has no filter,
no order and no window. -/
def meaningForgetful (b : Bag Nat) : ND (Ranked Nat) :=
  meaningBlock (fun _ => true) Nat.ble 0 none b >>= fun r =>
    meaningBlock (fun _ => true) (fun _ _ => true) 0 none r.toBag

/-- The composed evaluator of the same query on a stored order `l`. -/
def evalForgetful (l : List Nat) : List Nat :=
  evalBlock (fun _ => true) (fun _ _ => true) 0 none
    (evalBlock (fun _ => true) Nat.ble 0 none l)

/-- For each list `l` that is a permutation of `[1, 2]`: the composed evaluator gives
`[1, 2]`. The inner sort does not depend on the stored order, and the outer block is the
identity. -/
theorem evalForgetful_of_perm (l : List Nat) (h : l.Perm [1, 2]) : evalForgetful l = [1, 2] := by
  have keepAll (m : List Nat) : m.filter (fun _ => true) = m :=
    List.filter_eq_self.mpr fun _ _ => rfl
  simp only [evalForgetful, evalBlock, keepAll, stableSort_trivial, slice, List.drop_zero]
  exact natOrder.stableSort_eq_of_perm h

/-- The counterexample. The meaning on the bag of `[1, 2]` permits the list `[2, 1]` (through
some ranking), and for every stored order `l'` of the table (each permutation of `[1, 2]`)
the composed evaluator does not give `[2, 1]`.
Proof sketch: the inner block permits `[1, 2]` (`block_sample`), so the bag of its ranking
is the bag of `[2, 1]`; the outer block without order permits `[2, 1]` on it
(`block_sample`). The evaluator always gives `[1, 2]` (`evalForgetful_of_perm`). -/
theorem forgetful_not_realizable :
    (∃ r, meaningForgetful (Bag.ofList [1, 2]) r ∧ r.arrange [2, 1]) ∧
      ∀ l' : List Nat, l'.Perm [1, 2] → evalForgetful l' ≠ [2, 1] := by
  have total : ∀ x y, (Nat.ble x y || Nat.ble y x) = true := natOrder.total
  have trans : ∀ x y z, Nat.ble x y = true → Nat.ble y z = true → Nat.ble x z = true :=
    natOrder.trans
  refine ⟨?_, fun l' h e => by rw [evalForgetful_of_perm l' h] at e; cases e⟩
  obtain ⟨r1, hr1, hL1⟩ := block_sample (fun _ => true) Nat.ble total trans 0 none [1, 2] [1, 2]
    (.refl _)
  have bag1 : r1.toBag = Bag.ofList [2, 1] :=
    (((Bag.arrange_apply _ _).mp (Ranked.arrange_toBag hL1)).symm).trans
      (Bag.ofList_eq_iff.mpr (.swap 2 1 []))
  obtain ⟨r2, hr2, hL2⟩ := block_sample (fun _ => true) (fun _ _ => true) (fun _ _ => rfl)
    (fun _ _ _ _ _ => rfl) 0 none [2, 1] [2, 1] (.refl _)
  refine ⟨r2, ⟨r1, hr1, ?_⟩, hL2⟩
  show meaningBlock _ _ 0 none r1.toBag r2
  rw [bag1]
  exact hr2

end Belay.Experiments.Realizable
