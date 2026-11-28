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

end Ranked

end Belay.Sqlite.Model.Bags
