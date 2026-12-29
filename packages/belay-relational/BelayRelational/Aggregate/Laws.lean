import BelayRelational.Aggregate
import BelayRelational.Order.Laws

set_option doc.verso true

/-! Connect the executable array loop to independent half-open interval evaluation. -/
namespace Belay.Relational.Aggregate
open BelayFoundations
variable {A B I J W : Type}

/-- A summary gives the unit on empty input and merges every adjacent pair of lists exactly when it
folds singleton summaries in order. Proof sketch. Induct by splitting off one singleton. Conversely
use the fold equations for empty input and append. -/
theorem merge_iff (m : Combine W) (summary : List A → W) :
    (summary [] = m.unit ∧ ∀ xs ys, summary (xs ++ ys) = m.add (summary xs) (summary ys)) ↔
      ∀ xs, summary xs = m.total xs (fun a => summary [a]) := by
  constructor
  · rintro ⟨empty,merge⟩ xs
    induction xs with
    | nil => exact empty
    | cons a xs ih =>
      change summary ([a] ++ xs) = _
      rw [merge,ih]
      rfl
  · intro h
    refine ⟨h [], fun xs ys => ?_⟩
    rw [h (xs ++ ys), m.append, ← h xs, ← h ys]

/-- For any dependent expansion, if each active parent's child total equals its assigned contribution,
folding all expanded values equals folding those contributions. Absent IDs need no equation. Proof
sketch. Use the nested fold law then replace each active child total. -/
theorem contract (m : Combine W) (r : Family I A) {D : I → Type}
    (child : ∀ i, A → Family (D i) B) (value : B → W)
    (contribution : Occurrence I A → W)
    (h : ∀ o ∈ r.occurrences, m.total (child o.key o.value).rows value = contribution o) :
    m.total (r.extend child).rows value = m.total r.occurrences contribution := by
  rw [Family.rows_extend, m.nested]
  have e := List.map_congr_left h
  simpa only [m.project, Function.comp_def, id_eq] using
    congrArg (fun ys => m.total ys id) e

/-- If each present payload's child total equals its original contribution, expanding and folding
preserves the original total. Empty input needs no premise. Proof sketch. Collapse the nested fold and
substitute the local equalities on the source. -/
theorem conserve (m : Combine W) (r : Family I A) (child : A → Family J B)
    (value : B → W) (original : A → W)
    (ok : ∀ a ∈ r.rows, m.total (child a).rows value = original a) :
    m.total (r.bind child).rows value = m.total r.rows original := by
  rw [Family.rows_bind, m.nested]
  simpa only [m.project, Function.comp_def, id_eq] using
    congrArg (fun ys => m.total ys id) (List.map_congr_left ok)

/-- For every list and optional value, admitting that value into the summary equals summarizing the
list with it appended. Proof sketch. Split on presence and add the singleton contribution. -/
theorem appendOne (xs : List (Option Int)) (x : Option Int) :
    enter (summarize xs) x = summarize (xs ++ [x]) := by
  cases x <;> simp [enter,summarize,List.sum_append]

/-- For every nonempty list, removing the actual head from the summary yields the tail summary, even
for a missing head. Proof sketch. Split on the head and cancel a present contribution in both
coordinates. -/
theorem removeHead (xs : List (Option Int)) (x : Option Int) :
    leave (summarize (x::xs)) x = summarize xs := by
  cases x with
  | none => simp [leave,summarize]
  | some x =>
    simp [leave,summarize]
    omega

/-- For any head, remaining list and incoming value, removing the head then admitting the new value
gives the summary of the remaining list followed by that value. Proof sketch. Use the head removal and
append laws in sequence. -/
theorem slide (xs : List (Option Int)) (x y : Option Int) :
    enter (leave (summarize (x::xs)) x) y = summarize (xs ++ [y]) := by
  rw [removeHead,appendOne]

/-- For every list, its summary equals the ordered fold of the single-value contributions. Proof
sketch. Induct on the input, then split on whether the head contributes. -/
theorem summarize_total (xs : List (Option Int)) :
    summarize xs = combine.total xs (enter combine.unit) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change _ = combine.add (enter combine.unit x) (combine.total xs (enter combine.unit))
    rw [← ih]
    cases x <;> simp [combine,enter,summarize,Nat.add_comm]

/-- For any adjacent lists, the summary of their concatenation adds their component sums and counts. Proof sketch. Use {name}`summarize_total` and the fold append law. -/
theorem summarize_append (xs ys : List (Option Int)) :
    summarize (xs ++ ys) = combine.add (summarize xs) (summarize ys) := by
  simp only [summarize_total, combine.append]

/-- Permuting all values of a fixed frame preserves its exact sum and count. This says nothing about
which rows enter a frame. Proof sketch. Apply the permutation law of the commutative pair addition. -/
theorem summarize_perm {xs ys : List (Option Int)} (h : xs.Perm ys) :
    summarize xs = summarize ys := by
  rw [summarize_total, summarize_total]
  exact combine.perm (by intros; simp [combine, Int.add_comm, Nat.add_comm]) h _

/-- For any preceding count and list, the frame before processing any row has zero sum and zero count.
Proof sketch. The initial prefix is empty. -/
theorem initial (pre : Nat) (xs : List (Option Int)) :
    summarize (frame pre xs 0) = (0,0) := by simp [frame,Order.slice,summarize]

/-- For every in-bounds index, its new frame consists of the previous prefix after dropping expired
rows followed by the current value. Proof sketch. Split off the last element and show the lower bound
cannot skip it. -/
theorem frame_succ (pre : Nat) (xs : List (Option Int)) (i : Nat) (h : i < xs.length) :
    frame pre xs (i+1) = ((xs.take i).drop (i-pre)) ++ [xs[i]] := by
  rw [frame, Order.slice, Nat.succ_sub_succ_eq_sub, List.take_succ_eq_append_getElem h]
  exact List.drop_append_of_le_length (by simp; omega)

/-- At any prefix within the list and longer than the preceding count, the old frame starts with the
outgoing element followed by the retained suffix of the prefix. Proof sketch. Compute the lower bound
and expose the first element of the drop. -/
theorem frame_head (pre : Nat) (xs : List (Option Int)) (i : Nat)
    (hi : i ≤ xs.length) (h : pre < i) :
    frame pre xs i = xs[i-pre-1] :: (xs.take i).drop (i-pre) := by
  have lt : i-pre-1 < (xs.take i).length := by simp; omega
  rw [frame, Order.slice, show i-(pre+1) = i-pre-1 by omega,
    List.drop_eq_getElem_cons lt, List.getElem_take, show i-pre-1+1 = i-pre by omega]

/-- For every valid input index, the old summary after conditional eviction and insertion equals the
new frame summary. This equation describes values and does not count reads. Proof sketch. Expose the
new last row. Use the slide law when an old head expires and the append law otherwise. -/
theorem transition (pre : Nat) (xs : Array (Option Int)) (i : Nat) (h : i < xs.size) :
    let s := summarize (frame pre xs.toList i)
    (if pre < i then enter (leave s xs[i-pre-1]!) xs[i]! else enter s xs[i]!) =
      summarize (frame pre xs.toList (i+1)) := by
  have hi : i < xs.toList.length := by simpa
  dsimp only
  rw [frame_succ pre xs.toList i hi, Array.getElem_toList, getElem!_pos xs i h]
  split
  · rename_i hp
    rw [frame_head pre xs.toList i (by omega) hp, Array.getElem_toList,
        getElem!_pos xs (i-pre-1) (by omega), slide]
  · have h₁ : i - (pre+1) = 0 := by omega
    have h₂ : i - pre = 0 := by omega
    rw [frame, Order.slice,h₁,h₂,appendOne]

/-- Carry the output and accumulator across one iteration, dropping an expired value first. -/
private def step (emit : Acc → B) (pre : Nat) (xs : Array (Option Int))
    (z : Array B × Acc) (i : Nat) :=
  if pre < i then
    let s := enter (leave z.2 xs[i-pre-1]!) xs[i]!
    (z.1.push (emit s),s)
  else
    let s := enter z.2 xs[i]!
    (z.1.push (emit s),s)

/-- For every prefix length within the array, the loop has emitted the projected fresh summaries for
exactly that prefix and holds its final frame summary. Proof sketch. Induct on prefix length. Split
off the last iteration and use the transition equation in both eviction branches. -/
private theorem invariant (emit : Acc → B) (pre : Nat) (xs : Array (Option Int))
    (n : Nat) (hn : n ≤ xs.size) :
    (List.range n).foldl (step emit pre xs) (#[],0,0) =
      (((List.range n).map fun i => emit (summarize (frame pre xs.toList (i+1)))).toArray,
        summarize (frame pre xs.toList n)) := by
  induction n with
  | zero => simp [initial]
  | succ i ih =>
    rw [List.range_succ, List.foldl_append, ih (by omega), List.foldl_cons, List.foldl_nil,
        List.map_append, List.map_singleton]
    have e := transition pre xs i (by omega)
    dsimp only at e
    unfold step
    split <;> rename_i h
    · rw [ite_eq_left h] at e
      simp [e]
    · rw [ite_eq_right h] at e
      simp [e]

/-- For every output projection, width parameter and array, all loop outputs equal the projected fresh
frame summaries in order. Empty input gives no outputs. Proof sketch. Apply the prefix invariant at
the full size and project the output component of the elaborated loop. -/
theorem rollingWith_correct (emit : Acc → B) (pre : Nat) (xs : Array (Option Int)) :
    (rollingWith emit pre xs).toList = (reference pre xs.toList).map emit := by
  have e := congrArg (fun z => z.1.toList) (invariant emit pre xs xs.size (Nat.le_refl _))
  simp only at e
  simp [rollingWith, ← List.range_eq_range', ← apply_ite,reference,Function.comp_def]
  exact e

/-- For every array and preceding count, raw rolling states equal the entire list of freshly computed states. Proof sketch. Specialize {name}`rollingWith_correct` to identity. -/
theorem rolling_correct (pre : Nat) (xs : Array (Option Int)) :
    (rolling pre xs).toList = reference pre xs.toList := by
  simpa [rolling] using rollingWith_correct id pre xs

/-- For any projection and preceding count, the output array has exactly the input size, including
zero. Proof sketch. Take lengths in the full loop equality. -/
theorem rollingWith_size (emit : Acc → B) (pre : Nat) (xs : Array (Option Int)) :
    (rollingWith emit pre xs).size = xs.size := by
  simpa [reference] using congrArg List.length (rollingWith_correct emit pre xs)

/-- At every in-bounds position the raw result is the summary of the slice ending just after that row and starting at most the requested number of rows before it. Proof sketch. Use {name}`rolling_correct` and index the mapped range. -/
theorem rolling_at (pre : Nat) (xs : Array (Option Int)) (i : Nat) (hi : i < xs.size) :
    (rolling pre xs).toList[i]? =
      some (summarize (Order.slice xs.toList (i-pre) (i+1))) := by
  rw [rolling_correct,reference,List.getElem?_map,List.getElem?_range (by simpa)]
  simp [frame]

/-- For every projection, emitting it during the loop gives the same array as projecting all raw
states afterward. Proof sketch. Compare the two lists using the raw and projected correctness
equations. -/
theorem emit_fusion (emit : Acc → B) (pre : Nat) (xs : Array (Option Int)) :
    rollingWith emit pre xs = (rolling pre xs).map emit := by
  apply Array.toList_inj.mp
  rw [rollingWith_correct, Array.toList_map,rolling_correct]

end Belay.Relational.Aggregate
