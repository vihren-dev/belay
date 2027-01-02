import BelayFoundations.Math.Indexed
import BelayFoundations.Math.ListModel
import BelayFoundations.Math.Fold
import BelayFoundations.Math.Summary

set_option doc.verso true

/-! Check the indexed relations, list semantics, folds and summaries in
{lit}`BelayFoundations.Math`. Equal values can occupy different positions,
and a shared index must keep related observations together. -/

namespace FoundationTests.Math
open BelayFoundations ListModel Weighted

private def rows : List (Occurrence Nat Nat) := [⟨1,7⟩, ⟨2,7⟩]

/-- {name}`Indexed.joint` preserves correlation even with two results at one index. -/
example : ¬ Indexed.joint (fun (_ : Unit) (_ : Bool) => True) id id () (true,false) :=
  fun h => Bool.noConfusion (Indexed.joint_diag _ _ _ _ h)

/-- {name}`ListModel.support` and {name}`ListModel.bag` distinguish one projected
key from its two occurrences. The extensional check also excludes all other keys. -/
example : support (rows.map Occurrence.value) = (fun n => n = 7) ∧
    bag (rows.map Occurrence.value) = (fun n => if n = 7 then 2 else 0) := by
  constructor
  · funext n
    simp [support, rows]
  · funext n
    by_cases h : n = 7
    · subst n; rfl
    · simp [bag, rows, h, Ne.symm h]

/-- {name}`ListModel.toMap` lets the caller choose either outcome for a repeated key. -/
example : toMap (fun x _ => x) [(0,1),(0,2)] 0 = some 1 ∧
    toMap (fun _ y => y) [(0,1),(0,2)] 0 = some 2 := by decide

private def ids : Domain Nat := ⟨[1,2], by decide⟩
private def matchKey (a i : Nat) := a == 7 && (i == 1 || i == 2)
private def weight (a i : Nat) := if matchKey a i then 1 else 0

/-- {name}`Weighted.Algebra.union` and {name}`Weighted.Algebra.join` count alternatives
by addition and pairs by multiplication. Boolean weights collapse repeated witnesses. -/
example :
    sets.join (sets.union matchKey matchKey) (fun _ _ => true) 7 1 () = true ∧
    bags.join (bags.union weight weight) (fun _ _ => 3) 7 1 () = 6 ∧
    sets.join matchKey (fun _ _ => false) 7 1 () = false ∧
    bags.join weight (fun _ _ => 3) 7 3 () = 0 := by decide

/-- {name}`Weighted.projectAll` with both algebras agrees with the executable list
model at the repeated key, using a cover valid at every output. -/
example :
    projectAll sets matchKey ids (by simp [Uniform, Covers, matchKey, sets, ids]; grind) 7 =
      (rows.map Occurrence.value).contains 7 ∧
    projectAll bags weight ids (by simp [Uniform, Covers, weight, matchKey, bags, ids]; grind) 7 =
      bag (rows.map Occurrence.value) 7 := by decide

/-- {name}`ValidOrder` allows swapping equal payloads by distinct identity,
including a pin for the moved occurrence. -/
example : ValidOrder rows [⟨2,7⟩, ⟨1,7⟩] Order.free [⟨0,2⟩] := by
  refine ⟨List.Perm.swap _ _ _, by decide, List.Perm.swap _ _ _, ?_, ?_⟩
  · simp [Order.Respects, Order.free]
  · simp [Order.Pinned]

/-- {name}`Order.Pinned` excludes contradictory pins at one position in any order. -/
example (xs : List Nat) : ¬ Order.Pinned [⟨0,1⟩,⟨0,2⟩] xs := by
  intro h
  have := Order.pin_unique (i := 0) (a := 1) (b := 2) h (by simp) (by simp)
  contradiction

/-- {name}`Order.Strict` excludes a three-edge cycle even without an explicit self-loop. -/
example (p : Order.Strict Nat) (a : p.lt 1 2) (b : p.lt 2 3) : ¬ p.lt 3 1 :=
  Order.asymmetric p (p.trans a b)

private def sum := Combine.ofWeighted bags

/-- {name}`Combine.nested` and {name}`Combine.conserve` allow replacing a contiguous
group of shelves while preserving the total across all nested items. -/
example (before after : List (List Nat)) (old new : List Nat)
    (h : sum.total old id = sum.total new id) :
    sum.total (before ++ [old] ++ after).flatten id =
      sum.total (before ++ [new] ++ after).flatten id := by
  have same : sum.total [old] (fun xs => sum.total xs id) =
      sum.total [new] (fun xs => sum.total xs id) := by simp [Combine.total] at h ⊢; rw [h]
  rw [← List.flatMap_id, ← List.flatMap_id, sum.nested, sum.nested]
  exact
    sum.conserve before after [old] [new] (fun xs => sum.total xs id) same

/-- {name}`Combine.local_update` retains both adjacent totals after replacing one item. -/
example (xs ys : List Nat) (x : Nat) :
    sum.total (xs ++ [x] ++ ys) id = sum.total xs id + x + sum.total ys id := by
  rw [sum.local_update, show sum.total [x] id = x from Nat.add_zero x]
  rfl

private def eraseOne (xs : List Nat) (_ : Unit) := xs.erase 1
private def present (xs : List Nat) := xs.contains 1
private def copies (xs : List Nat) := bag xs 1

/-- {name}`Summary.Stable` fails for membership because deletion separates one copy from two. -/
example : ¬ Summary.Stable present eraseOne := by
  intro h
  have bad : false = true := h () [1] [1,1] rfl
  contradiction

/-- {name}`Summary.executable` certifies the count updater for every list and every
number of deletions, including deletion after the last occurrence. -/
example (xs : List Nat) (es : List Unit) :
    decide (0 < es.foldl (fun n _ => n - 1) (copies xs)) =
      present (es.foldl eraseOne xs) := by
  apply Summary.executable copies eraseOne present (fun n => decide (0 < n)) (fun n _ => n - 1)
  · intro s
    simp [copies, present, bag, List.count_pos_iff]
  · exact fun _ _ => List.count_erase_self.symm
end FoundationTests.Math
