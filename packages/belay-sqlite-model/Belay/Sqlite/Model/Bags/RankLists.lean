import Belay.Sqlite.Model.Bags.Rank
import Belay.Sqlite.Model.Bags.Sample

set_option doc.verso true

/-!
# The tie groups of a list

{name}`Belay.Sqlite.Model.Bags.Ranked.rank` gives the meaning of ORDER BY on a bag. A model
that reads its rows as a list computes the same ranking with {lit}`rankLists`: the insertion
sort of the list, split into tie groups. The insertion sort uses only structural recursion, so the kernel can evaluate it.
-/

namespace Belay.Sqlite.Model.Bags

namespace Ranked
variable {α : Type} (le : α → α → Bool)

/-- The tie groups of the rows of {lit}`l` by {lit}`le`, each as a list: the insertion sort of
{lit}`l`, split into runs of rows that tie. For example, by the order of the first component,
the rows {lit}`[(2, a), (1, b), (2, c)]` give the groups {lit}`[[(1, b)], [(2, a), (2, c)]]`.
Without ORDER BY, use {lit}`fun _ _ => true`: every pair of rows ties, and the rows of a list
with rows are one group. -/
def rankLists (l : List α) : List (List α) := tieGroups (ties le) (stableSort le l)

/-- For each total and transitive {lit}`le` and list {lit}`l`: ORDER BY with {lit}`le` on the bag of
{lit}`l` permits exactly one ranking, the groups of {name}`rankLists`, each as a bag.
Proof sketch: each arrangement of the bag is a permutation of {lit}`l`. Its merge sort and the
insertion sort of {lit}`l` are sorted permutations of each other, so their tie groups are equal
as bags ({name}`tieGroups_bags_eq_of_perm`). -/
theorem rank_ofList (total : ∀ x y, le x y || le y x)
    (trans : ∀ x y z, le x y → le y z → le x z) (l : List α) :
    rank le (Bag.ofList l) = pure ((rankLists le l).map Bag.ofList) := by
  have same (m : List α) (p : m.Perm l) :
      (tieGroups (ties le) (m.mergeSort le)).map Bag.ofList = (rankLists le l).map Bag.ofList :=
    tieGroups_bags_eq_of_perm le total trans _ (m.mergeSort le) (stableSort le l) (Nat.le_refl _)
      (List.pairwise_mergeSort trans total m) (stableSort_sorted le trans total l)
      ((List.mergeSort_perm m le).trans (p.trans (stableSort_perm le l).symm))
  refine ND.ext fun r => ⟨?_, fun e => ⟨l, rfl, e.trans (same l (.refl l)).symm⟩⟩
  rintro ⟨m, hm, rfl⟩
  exact same m (Bag.ofList_eq_iff.mp hm)

/-- For each total and transitive {lit}`le`, bound {lit}`n` and list {lit}`s` with at most {lit}`n` rows,
sorted by {lit}`le`, and each list {lit}`L`: if the tie groups of {lit}`s`, each as a bag, permit {lit}`L`, then
{lit}`L` is a permutation of {lit}`s` and is sorted by {lit}`le`. The bound {lit}`n` gives the induction.
Proof sketch: induction on {lit}`n`. The first group is the rows that tie the first row
({name}`tieGroups_sorted_cons`); each of its rows is at most each later row, and the rows of
each group tie each other. -/
private theorem arrange_tieGroups_of_sorted (total : ∀ x y, (le x y || le y x) = true)
    (trans : ∀ x y z, le x y = true → le y z = true → le x z = true) :
    ∀ (n : Nat) (s : List α), s.length ≤ n → s.Pairwise (fun u v => le u v = true) → ∀ L : List α,
      arrange ((tieGroups (ties le) s).map Bag.ofList) L → L.Perm s ∧ L.Pairwise (fun u v => le u v = true)
  | _, [], _, _, L, h => by
    have : L = [] := h
    subst this; exact ⟨.refl _, .nil⟩
  | 0, _ :: _, short, _, _, _ => absurd short (by simp)
  | n + 1, x :: xs, short, sorted, L, h => by
    have refl : ∀ u, le u u = true := fun u => by simpa using total u u
    have ties_iff : ∀ u v, ties le u v = true ↔ le u v = true ∧ le v u = true := by simp [ties]
    rw [tieGroups_sorted_cons le total trans x xs sorted, List.map_cons] at h
    obtain ⟨l₁, h₁, l₂, h₂, rfl⟩ := h
    have rest_sorted := sorted.sublist (List.filter_sublist (p := fun v => !ties le x v))
    have rest_short : ((x :: xs).filter fun v => !ties le x v).length ≤ n := by
      have : ties le x x = true := (ties_iff x x).mpr ⟨refl x, refl x⟩
      simp only [List.filter_cons, this, Bool.not_true] at short ⊢
      simp only [List.length_cons] at short
      exact Nat.le_trans (List.length_filter_le _ _) (by simpa using short)
    obtain ⟨p₂, s₂⟩ := arrange_tieGroups_of_sorted total trans n _ rest_short rest_sorted l₂ h₂
    have p₁ : l₁.Perm ((x :: xs).filter (ties le x)) := Bag.ofList_eq_iff.mp h₁
    have first : ∀ v ∈ x :: xs, le x v = true := fun v hv => by
      rcases List.mem_cons.mp hv with rfl | hv
      · exact refl v
      · exact (List.pairwise_cons.mp sorted).1 v hv
    have tie_of : ∀ u ∈ l₁, ties le x u = true := fun u hu => (List.mem_filter.mp (p₁.mem_iff.mp hu)).2
    have inside : ∀ v ∈ l₂, v ∈ x :: xs := fun v hv => (List.mem_filter.mp (p₂.mem_iff.mp hv)).1
    refine ⟨(p₁.append p₂).trans (List.filter_append_perm _ _), List.pairwise_append.mpr ⟨?_, s₂, ?_⟩⟩
    · exact List.pairwise_of_forall_mem_list fun u hu v hv =>
        trans u x v ((ties_iff x u).mp (tie_of u hu)).2 ((ties_iff x v).mp (tie_of v hv)).1
    · exact fun u hu v hv => trans u x v ((ties_iff x u).mp (tie_of u hu)).2 (first v (inside v hv))

/-- For each total and transitive {lit}`le` and all lists {lit}`l` and {lit}`L`: the groups of
{name}`rankLists`, each as a bag, permit {lit}`L` if and only if {lit}`L` is a permutation of {lit}`l` that is
sorted by {lit}`le`. So ORDER BY permits exactly the sorted orders of the rows.
Proof sketch: a permitted list is a sorted permutation of the sort of {lit}`l`. Conversely, a sorted
permutation {lit}`L` of {lit}`l` is its own sort, so its tie groups are the ranking
({name}`rank_ofList`), and they permit their concatenation, which is {lit}`L`. -/
theorem arrange_rankLists (total : ∀ x y, (le x y || le y x) = true)
    (trans : ∀ x y z, le x y = true → le y z = true → le x z = true) (l L : List α) :
    arrange ((rankLists le l).map Bag.ofList) L ↔ L.Perm l ∧ L.Pairwise (fun u v => le u v = true) := by
  constructor
  · intro h
    obtain ⟨p, s⟩ := arrange_tieGroups_of_sorted le total trans _ _ (Nat.le_refl _)
      (stableSort_sorted le trans total l) L h
    exact ⟨p.trans (stableSort_perm le l), s⟩
  · rintro ⟨p, s⟩
    have eq : (rankLists le l).map Bag.ofList = (tieGroups (ties le) L).map Bag.ofList := by
      have h := rank_ofList le total trans l
      have hL : rank le (Bag.ofList l) ((tieGroups (ties le) (L.mergeSort le)).map Bag.ofList) :=
        ⟨L, Bag.ofList_eq_iff.mpr p, rfl⟩
      rw [h, List.mergeSort_of_pairwise s] at hL
      exact hL.symm
    rw [eq]
    simpa [flatten_tieGroups] using arrange_map_ofList (tieGroups (ties le) L)

end Ranked

end Belay.Sqlite.Model.Bags
