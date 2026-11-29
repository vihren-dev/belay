import Belay.Sqlite.Model.Bags.RankLists
import Belay.Sqlite.Model.Bags.Window

/-!
# List laws for the realizability experiment

General laws about lists that the realizability proofs need and that the bag module lacks.
Each one holds for any element type and any condition or order.
-/

namespace Belay.Experiments.Realizable

open Belay.Sqlite.Model.Bags

variable {α : Type}

/-- For each `le`, row `item` and list `items`: if `le y item` holds for every row `y` of
`items`, then the stable insertion puts `item` at the end. No totality or transitivity is
needed.
Proof sketch: induction on `items`; each row before the insertion point compares less than or
equal to `item`, so the insertion passes it and continues with the tail. -/
theorem insertStable_of_forall_le (le : α → α → Bool) (item : α) :
    ∀ items : List α, (∀ y ∈ items, le y item = true) →
      insertStable le item items = items ++ [item]
  | [], _ => rfl
  | head :: tail, all => by
    have rest := insertStable_of_forall_le le item tail fun y hy => all y (by simp [hy])
    simp [insertStable, all head (by simp), rest]

/-- For each `le` and list `l` sorted by `le` (each row is `le` each later row): the stable
sort of `l` is `l`. No totality or transitivity is needed.
Proof sketch: the sort folds the rows into a start list; by induction, when `start ++ rest`
is sorted, each insertion appends the row, so the fold gives `start ++ rest`. -/
theorem stableSort_of_pairwise (le : α → α → Bool) (l : List α)
    (sorted : l.Pairwise (fun a b => le a b = true)) : stableSort le l = l := by
  suffices ∀ (rest start : List α), (start ++ rest).Pairwise (fun a b => le a b = true) →
      rest.foldl (fun s x => insertStable le x s) start = start ++ rest from
    this l [] sorted
  intro rest
  induction rest with
  | nil => intro start _; simp
  | cons x xs ih =>
    intro start h
    have before : ∀ y ∈ start, le y x = true :=
      fun y hy => (List.pairwise_append.mp h).2.2 y hy x (by simp)
    simp only [List.foldl_cons, insertStable_of_forall_le le x start before]
    rw [ih (start ++ [x]) (by simpa using h)]
    simp

/-- For each list `l`: the stable sort of `l` by `fun _ _ => true` (no ORDER BY) is `l`.
Every list is pairwise sorted under the always-true relation, so `stableSort_of_pairwise`
applies. -/
theorem stableSort_trivial (l : List α) : stableSort (fun _ _ => true) l = l :=
  stableSort_of_pairwise _ l (List.pairwise_of_forall_mem_list fun _ _ _ _ => rfl)

/-- For each condition `p` and all lists `l` and `M`: if `M` is a permutation of the rows of
`l` that satisfy `p`, then some permutation `l'` of `l` has exactly `M` as its filter by `p`.
The witness puts `M` first and the rows that fail `p` after it. -/
theorem exists_perm_filter_eq (p : α → Bool) {l M : List α} (h : M.Perm (l.filter p)) :
    ∃ l' : List α, l'.Perm l ∧ l'.filter p = M := by
  refine ⟨M ++ l.filter (fun x => !p x),
    (h.append_right _).trans (List.filter_append_perm p l), ?_⟩
  have keep : M.filter p = M :=
    List.filter_eq_self.mpr fun x hx => (List.mem_filter.mp (h.mem_iff.mp hx)).2
  have drop : (l.filter (fun x => !p x)).filter p = [] :=
    List.filter_eq_nil_iff.mpr fun x hx => by simpa using (List.mem_filter.mp hx).2
  rw [List.filter_append, keep, drop, List.append_nil]

/-- For each `k` and all lists `D` and `M`: if `M` is a permutation of the first `k` rows of
`D`, then some permutation of `D` has exactly `M` as its first `k` rows. The witness is `M`
followed by the rows of `D` after the first `k`. -/
theorem exists_perm_take_eq (k : Nat) {D M : List α} (h : M.Perm (D.take k)) :
    ∃ D' : List α, D'.Perm D ∧ D'.take k = M := by
  refine ⟨M ++ D.drop k, (h.append_right _).trans (by rw [List.take_append_drop]), ?_⟩
  have len : M.length = min k D.length := by rw [h.length_eq, List.length_take]
  rw [List.take_append, List.take_of_length_le (by omega)]
  by_cases hk : k ≤ D.length
  · rw [show k - M.length = 0 by omega, List.take_zero, List.append_nil]
  · rw [List.drop_eq_nil_of_le (by omega), List.take_nil, List.append_nil]

/-- For each `s` and all lists `F` and `N`: if `N` is a permutation of the rows of `F` after
the first `s`, then some permutation of `F` has exactly `N` after its first `s` rows. The
witness is the first `s` rows of `F` followed by `N`. -/
theorem exists_perm_drop_eq (s : Nat) {F N : List α} (h : N.Perm (F.drop s)) :
    ∃ F' : List α, F'.Perm F ∧ F'.drop s = N := by
  refine ⟨F.take s ++ N, (h.append_left _).trans (by rw [List.take_append_drop]), ?_⟩
  rw [List.drop_append, List.drop_of_length_le (by simp; omega)]
  by_cases hs : s ≤ F.length
  · rw [List.length_take, show s - min s F.length = 0 by omega, List.drop_zero, List.nil_append]
  · rw [List.drop_eq_nil_of_le (as := F) (i := s) (by omega)] at h
    rw [h.eq_nil]
    simp

/-- For each offset `skip`, limit `keep` and all lists `F` and `M`: if `M` is a permutation of
the slice of `F`, then some permutation of `F` has exactly `M` as its slice. So the slices of
the permutations of a list are closed under permutation.
Proof sketch: permute the rows after the offset (`exists_perm_drop_eq`), and inside
them the rows within the limit (`exists_perm_take_eq`). -/
theorem exists_perm_slice_eq (skip : Nat) (keep : Option Nat) {F M : List α}
    (h : M.Perm (slice skip keep F)) : ∃ F' : List α, F'.Perm F ∧ slice skip keep F' = M := by
  cases keep with
  | none => exact exists_perm_drop_eq skip h
  | some k =>
    obtain ⟨D', pD, eD⟩ := exists_perm_take_eq k h
    obtain ⟨F', pF, eF⟩ := exists_perm_drop_eq skip pD
    exact ⟨F', pF, by simp [slice, eF, eD]⟩

end Belay.Experiments.Realizable
