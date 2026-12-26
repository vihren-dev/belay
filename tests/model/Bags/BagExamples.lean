import Belay.Sqlite.Model

set_option doc.verso true

/-!
# Small examples of bags

Equality of bags of a type with decidable equality is decidable through {name}`List.isPerm`. The
kernel evaluates it directly, so {lit}`decide +kernel` settles equalities of literal bags. For a type
with a sort order, the sample gives a second decision: the kernel sorts both bags and compares
the sorted lists. The enumerations of the choices compute on lists, so the kernel also checks
their results on literal rows, and their laws turn these results into facts about the meaning.
A property of every arrangement is decided through the permutations of each group.
-/

open Belay
open Belay.Sqlite.Model.Bags

example : Bag.ofList [1, 2, 3] = Bag.ofList [3, 1, 2] := by decide +kernel
example : Bag.ofList [1, 2, 3] ≠ Bag.ofList [3, 1, 1] := by decide +kernel
example : Bag.ofList [1, 2, 3] = Bag.ofList [3, 1, 2] := by decide
example : Bag.ofList (List.range 40) = Bag.ofList (List.range 40).reverse := by decide +kernel

/-- The order of natural numbers as a sort order. -/
def natOrder : SortOrder Nat where
  le a b := decide (a ≤ b)
  total a b := by simp only [Bool.or_eq_true, decide_eq_true_eq]; omega
  trans a b c := by simp only [decide_eq_true_eq]; omega
  antisymm a b := by simp only [decide_eq_true_eq]; omega

example : (Bag.ofList [3, 1, 2, 1]).sample natOrder = [1, 1, 2, 3] := by decide +kernel
example : Bag.ofList [1, 2, 3] = Bag.ofList [3, 1, 2] := (Bag.sample_eq_iff natOrder _ _).mp rfl

section
/-- The sample decision for bags of natural numbers, tried before the generic decision. -/
local instance (priority := high) natBagDecEq : DecidableEq (Bag Nat) := Bag.decEqBySample natOrder
example : Bag.ofList (List.range 40) = Bag.ofList (List.range 40).reverse := by decide +kernel
end

/-! ## The enumerations of the choices -/

/-- Rows ordered by their first component: {lit}`(2, 0)` and {lit}`(2, 2)` tie. -/
def byFirst (a b : Nat × Nat) : Bool := decide (a.1 ≤ b.1)

example : Ranked.rankLists byFirst [(2, 0), (1, 1), (2, 2)] = [[(1, 1)], [(2, 0), (2, 2)]] := by
  decide +kernel

example : Ranked.rank byFirst (Bag.ofList [(2, 0), (1, 1), (2, 2)]) =
    pure [Bag.ofList [(1, 1)], Bag.ofList [(2, 2), (2, 0)]] := by
  rw [Ranked.rank_ofList byFirst (fun a b => by simp only [byFirst, Bool.or_eq_true, decide_eq_true_eq]; omega)
    (fun a b c => by simp only [byFirst, decide_eq_true_eq]; omega)]
  congr 1
  decide +kernel

example : Ranked.arrange ((Ranked.rankLists byFirst [(2, 0), (1, 1), (2, 2)]).map Bag.ofList)
    [(1, 1), (2, 2), (2, 0)] := by
  decide +kernel

example : ¬ Ranked.arrange ((Ranked.rankLists byFirst [(2, 0), (1, 1), (2, 2)]).map Bag.ofList)
    [(2, 0), (1, 1), (2, 2)] := by
  decide +kernel

example : Ranked.permits [Bag.ofList [1, 2], Bag.ofList [3]] [2, 1, 3] = true := by decide +kernel
example : Ranked.permits [Bag.ofList [1, 2], Bag.ofList [3]] [1, 3, 2] = false := by decide +kernel

/-- The first two rows agree. The next group can start with either 2 or 3. -/
private def tiedRows : Ranked Nat :=
  [Bag.ofList [], Bag.ofList [1, 1], Bag.ofList [], Bag.ofList [2, 2, 3], Bag.ofList [4]]

example : tiedRows.permitsPrefix [] = true := by decide +kernel
example : tiedRows.permitsPrefix [1] = true := by decide +kernel
example : tiedRows.permitsPrefix [1, 1, 3, 2] = true := by decide +kernel
example : tiedRows.permitsPrefix [1, 1, 2, 2] = true := by decide +kernel
example : tiedRows.permitsPrefix [1, 1, 2, 3, 2, 4] = true := by decide +kernel
example : tiedRows.permitsPrefix [1, 1, 3, 3] = false := by decide +kernel
example : tiedRows.permitsPrefix [1, 1, 2, 4] = false := by decide +kernel
example : tiedRows.uniquePrefix 0 = true := by decide +kernel
example : tiedRows.uniquePrefix 1 = true := by decide +kernel
example : tiedRows.uniquePrefix 2 = true := by decide +kernel
example : tiedRows.uniquePrefix 3 = false := by decide +kernel

-- Taking more rows than exist gives the complete list. A longer observation cannot match.
example : Ranked.uniquePrefix [Bag.ofList [1, 1]] 3 = true := by decide +kernel
example : tiedRows.uniquePrefix 7 = false := by decide +kernel
example : Ranked.permitsPrefix [Bag.ofList [1, 1]] [1, 1, 1] = false := by decide +kernel

example : ∀ a ∈ Bag.ofList [3, 1, 2], a < 4 := by decide +kernel

example : Bag.subBagsOf 1 [1, 1, 2] = [Bag.ofList [1], Bag.ofList [2]] := by decide +kernel

-- LIMIT 40 on 40 rows has one result. `Bag.sublistsOfLength` skips each branch that leaves out
-- a row, so the kernel builds one sublist, not one for each of the 2^40 subsets of the rows.
example : Bag.subBagsOf 40 (List.range 40) = [Bag.ofList (List.range 40)] := by decide +kernel

example : (Bag.ofList [1, 1, 2]).take 1 (Bag.ofList [2]) :=
  (Bag.mem_subBagsOf 1 [1, 1, 2] _).mp (by decide +kernel)

example : Ranked.windowResults 1 (some 1) [[1, 2], [3]] = [[Bag.ofList [1]], [Bag.ofList [2]]] := by
  decide +kernel

example : Ranked.windowResults 1 none [[1, 2], [3]] =
    [[Bag.ofList [1], Bag.ofList [3]], [Bag.ofList [2], Bag.ofList [3]]] := by
  decide +kernel

example : Ranked.window 1 (some 1) [Bag.ofList [1, 2], Bag.ofList [3]] [Bag.ofList [2]] :=
  (Ranked.mem_windowResults 1 (some 1) [[1, 2], [3]] _).mp (by decide +kernel)

/-- Rows that end with the same digit are the same, as a collation that does not identify only
equal rows. -/
def sameDigit (a b : Nat) : Bool := a % 10 == b % 10

example : Bag.distinctResults sameDigit [1, 11, 2] = [Bag.ofList [1, 2], Bag.ofList [11, 2]] := by
  decide +kernel

example : (Bag.ofList [1, 11, 2]).distinct sameDigit (Bag.ofList [2, 11]) :=
  (Bag.mem_distinctResults sameDigit [1, 11, 2] (by decide) (by decide) (by decide) _).mp
    (by decide +kernel)

example : Ranked.canon [Bag.ofList [1, 1], Bag.ofList [], Bag.ofList [2, 3]] =
    [Bag.ofList [1], Bag.ofList [1], Bag.ofList [2, 3]] := by
  decide +kernel

example : insertEverywhere 0 [1, 2] = [[0, 1, 2], [1, 0, 2], [1, 2, 0]] := by decide
example : permutationsOf [1, 2] = [[1, 2], [2, 1]] := by decide
example : ∀ l, (Bag.ofList [1, 2, 3]).arrange l → l.length = 3 := by decide +kernel
example : ¬ ∀ l, (Bag.ofList [1, 2]).arrange l → l = [1, 2] := by decide +kernel
example : ∀ l, Ranked.arrange [Bag.ofList [1, 2], Bag.ofList [3]] l → l.getLast? = some 3 := by
  decide +kernel

/-! ## Joins, groups, one choice for each row, and certain results -/

example : (Bag.ofList [1, 2]).flatMap (fun a => Bag.ofList [a, a + 10]) =
    Bag.ofList [12, 1, 11, 2] := by
  decide +kernel

/-- Equality of the last digit is an equivalence, so it can group rows. -/
theorem sameDigit_equivalence : Equivalence fun a b => sameDigit a b = true where
  refl _ := by simp [sameDigit]
  symm h := by simp only [sameDigit, beq_iff_eq] at h ⊢; exact h.symm
  trans h₁ h₂ := by simp only [sameDigit, beq_iff_eq] at h₁ h₂ ⊢; exact h₁.trans h₂

example : Bag.groupBy sameDigit sameDigit_equivalence (Bag.ofList [1, 2, 11]) =
    Bag.ofList [Bag.ofList [2], Bag.ofList [11, 1]] := by
  decide +kernel

example : (Bag.ofList [1, 2]).traverse (fun a b => b = a ∨ b = a + 10) (Bag.ofList [12, 1]) := by
  have h := Bag.traverse_sample (fun a b => b = a ∨ b = a + 10)
    ((ND.mapM_apply _ [1, 2] [1, 12]).mpr ⟨[(1, 1), (2, 12)], rfl, rfl, by decide⟩)
  rwa [(by decide +kernel : Bag.ofList [1, 12] = Bag.ofList [12, 1])] at h

example : ND.Certain ((Bag.ofList [3, 1, 2]).aggregate List.length) :=
  ⟨_, Bag.aggregate_of_perm _ (fun _ _ p => p.length_eq) _⟩

example : (Bag.ofList [1, 2]).take 1 ≤ fun c => c.card = 1 := fun c h => by
  rw [Bag.take_iff] at h
  simpa using h.2

example : (Bag.ofList [2, 1]).take 1 (Bag.ofList [2]) := Bag.take_sample 1 [2, 1]

/-! ## A map that drops rows, and the window over arranged tie groups -/

example : Bag.filterMap (fun n => if n = 0 then none else some (n + 1)) (Bag.ofList [0, 1, 2]) =
    Bag.ofList [3, 2] := by
  decide +kernel

-- HAVING keeps the records that are present.
example : Bag.filterMap id (Bag.ofList [some 1, none, some 2]) = Bag.ofList [2, 1] := by
  decide +kernel

-- OFFSET 1 and LIMIT 2 over the arranged tie groups `[1, 2]` and `[3, 4]`.
example : Ranked.windowLists 1 (some 2) [[1, 2], [3, 4]] = [[2], [3]] := by decide +kernel
example : Ranked.windowLists 1 (some 2) [[2, 1], [4, 3]] = [[1], [4]] := by decide +kernel
