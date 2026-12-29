import BelayRelational.Order.Laws
import Belay.Sqlite.Model.Bags

set_option doc.verso true

/-! Check that the SQLite model and {name}`List.mergeSort` keep tied rows in the same order.
The model inserts later items after peers. Lean inserts earlier items before peers. -/
namespace RelationalTests.SqliteSort
open Belay.Relational Belay.Sqlite.Model.Bags
variable {A I : Type} (le : A → A → Bool)

/-- Insert the earliest item into a suffix. Local proof device only. -/
private def early (x : A) : List A → List A
  | [] => [x]
  | z :: zs => if le x z then x :: z :: zs else z :: early x zs

variable (tr : ∀ a b c, le a b → le b c → le a c)
  (tot : ∀ a b, le a b || le b a)
include tr tot

/-- Processing opposite ends in either order preserves the whole list. -/
private theorem commute (x y : A) (xs : List A) :
    insertStable le y (early le x xs) = early le x (insertStable le y xs) := by
  induction xs with
  | nil => simp [early,insertStable]
  | cons z zs ih =>
    by_cases h : le x z
    · by_cases g : le z y
      · simp [early,insertStable,h,g,tr x z y h g]
      · simp [early,insertStable,h,g]
    · by_cases g : le z y
      · simp [early,insertStable,h,g,ih]
      · have yz : le y z := by simpa [g] using tot z y
        have xy : ¬ le x y := fun v => h (tr x y z v yz)
        simp [early,insertStable,h,g,xy]

/-- An item inserted first remains ahead of all later peers. -/
private theorem head (x : A) (xs : List A) :
    stableSort le (x :: xs) = early le x (stableSort le xs) := by
  have move (ys : List A) : ∀ acc,
      ys.foldl (fun l a => insertStable le a l) (early le x acc) =
      early le x (ys.foldl (fun l a => insertStable le a l) acc) := by
    induction ys with
    | nil => intro; rfl
    | cons a ys ih => intro acc; rw [List.foldl_cons,commute le tr tot,List.foldl_cons,ih]
  exact move xs []

omit tr tot in
/-- The order on either side of the newly inserted head determines its position. -/
private theorem splitAt (x : A) (l r : List A) (before : ∀ y ∈ l, !le x y)
    (after : ∀ y ∈ r, le x y) : early le x (l ++ r) = l ++ x :: r := by
  induction l with
  | nil =>
    cases r with
    | nil => rfl
    | cons y ys => simp [early,after y List.mem_cons_self]
  | cons y ys ih =>
    have h := before y List.mem_cons_self
    simp only [Bool.not_eq_true'] at h
    simp [early,h,ih (fun z hz => before z (List.mem_cons_of_mem _ hz))]

/-- Both sorts give the same list for every total, transitive comparison, including ties.
Proof sketch. Induct on the input. Move the head insertion past all later insertions,
then identify its exact position in the sorted tail. -/
theorem stable_eq (xs : List A) : stableSort le xs = xs.mergeSort le := by
  induction xs with
  | nil => simp [stableSort]
  | cons a xs ih =>
    obtain ⟨l,r,whole,tail,prior⟩ := List.mergeSort_cons tr tot a xs
    have sorted := List.pairwise_mergeSort tr tot (a::xs)
    rw [whole] at sorted
    have next := (List.pairwise_cons.mp (List.pairwise_append.mp sorted).2.1).1
    rw [head le tr tot,ih,tail,whole,splitAt le a l r prior next]

omit tr tot in
/-- Reduce a concrete relational layout via the production structural sort. -/
theorem compute (q : Order.Ranking A) [DecidableRel q.le] (r : Family I A)
    (xs : List (BelayFoundations.Occurrence I A)) (h : xs.Perm r.occurrences) :
    (Order.realize q r xs h).view.occurrences =
      stableSort (fun x y => decide (q.le x.value y.value)) xs := by
  symm
  exact stable_eq _ (by simp only [decide_eq_true_eq]; exact fun _ _ _ => q.trans)
    (by intro a b; simp [q.total a.value b.value]) xs

/-- A tied A,B,A layout distinguishes stable sorting from sorting up to permutation. -/
private def asc : Order.Ranking Nat := ⟨Nat.le,Nat.le_total,Nat.le_trans⟩
/-- Compare the example values by the usual order on natural numbers. -/
private instance : DecidableRel asc.le := fun x y => inferInstanceAs (Decidable (x ≤ y))

/-- The two equal values must keep their relative order and original IDs. -/
example : let rows := Family.ofList [1,2,1]
    (Order.realize asc rows rows.occurrences (.refl _)).view.occurrences.map
      BelayFoundations.Occurrence.key = [0,2,1] := by
  dsimp only
  rw [compute]
  decide

end RelationalTests.SqliteSort
