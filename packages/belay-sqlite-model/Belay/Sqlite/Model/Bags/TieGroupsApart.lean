module

public import Belay.Sqlite.Model.Bags.Bag
public import Belay.Sqlite.Model.Bags.RankLists
public import Belay.Sqlite.Model.Bags.Sample
public import Belay.Sqlite.Model.Bags.TieGroups
import Belay.Sqlite.Model.Bags.BagLaws
import Belay.Sqlite.Model.Bags.RankListsLaws
import Belay.Sqlite.Model.Bags.TieGroupsLaws
import all Belay.Sqlite.Model.Bags.Bag
import all Belay.Sqlite.Model.Bags.ND
import all Belay.Sqlite.Model.Bags.Rank
import all Belay.Sqlite.Model.Bags.RankLists
import all Belay.Sqlite.Model.Bags.Ranked
import all Belay.Sqlite.Model.Bags.Sample
import all Belay.Sqlite.Model.Bags.TieGroups

public section

set_option doc.verso true

/-!
# The tie groups of a sorted list are apart

The tie groups of a list are not empty, and their rows are the rows of the list. For a sorted
list, no two groups share a row: each row is in the group of the rows that tie it. So a group is
known by any of its arrangements, and a list of arrangements can name the group of each entry
by a permutation test. The ranking of the rows of a list does not depend on their order
({lit}`rankLists_perm`).
-/

namespace Belay.Sqlite.Model.Bags

namespace Ranked
variable {α : Type}

/-- For each {lit}`tie` and list {lit}`l`: no tie group of {lit}`l` is empty.
Proof sketch: induction on {lit}`l`; each case of {name}`tieGroups` puts the first row into the
first group or into a new group of one row. -/
theorem tieGroups_ne_nil (tie : α → α → Bool) : ∀ (l : List α), ∀ g ∈ tieGroups tie l, g ≠ []
  | [] => by simp [tieGroups]
  | x :: xs => by
    have ih := tieGroups_ne_nil tie xs
    unfold tieGroups
    split
    · rename_i y g gs h
      rw [h] at ih
      split
      · intro g' hg'
        rcases List.mem_cons.mp hg' with rfl | hg'
        · simp
        · exact ih g' (List.mem_cons_of_mem _ hg')
      · intro g' hg'
        rcases List.mem_cons.mp hg' with rfl | hg'
        · simp
        · exact ih g' hg'
    · rename_i gs h
      rw [h] at ih
      exact absurd rfl (ih [] (List.mem_cons_self ..))
    · intro g' hg'
      simp_all

/-- For each {lit}`tie`, list {lit}`l`, tie group {lit}`g` of {lit}`l` and row {lit}`a` of
{lit}`g`: {lit}`a` is a row of {lit}`l`.
Proof sketch: the groups, concatenated, are {lit}`l` ({name}`flatten_tieGroups`). -/
theorem mem_of_mem_tieGroups (tie : α → α → Bool) {l : List α} {g : List α}
    (hg : g ∈ tieGroups tie l) {a : α} (ha : a ∈ g) : a ∈ l := by
  rw [← flatten_tieGroups tie l]
  exact List.mem_flatten.mpr ⟨g, hg, ha⟩

variable (le : α → α → Bool)

/-- For every comparison and input list, the ranked groups are the tie groups of
the sorted rows. Proof sketch: reduce the definition of {name}`rankLists`. -/
theorem rankLists_eq (rows : List α) : rankLists le rows = tieGroups (ties le) (stableSort le rows) := by
  rfl

/-- For each total and transitive {lit}`le`, bound {lit}`n` and list {lit}`s` with at most
{lit}`n` rows that is sorted by {lit}`le`: no row is in two different positions of the tie groups
of {lit}`s`. For each two groups, the first before the second, no row of the first group is a row
of the second group. The bound {lit}`n` gives the induction.
Proof sketch: induction on {lit}`n`. The first group is the rows that tie the first row, and the
other groups are the tie groups of the rows that do not tie it ({name}`tieGroups_sorted_cons`). -/
theorem tieGroups_sorted_apart (total : ∀ x y, (le x y || le y x) = true)
    (trans : ∀ x y z, le x y = true → le y z = true → le x z = true) :
    ∀ (n : Nat) (s : List α), s.length ≤ n → s.Pairwise (fun u v => le u v = true) →
      (tieGroups (ties le) s).Pairwise (fun g h => ∀ a ∈ g, a ∉ h)
  | _, [], _, _ => by simp [tieGroups]
  | 0, _ :: _, short, _ => absurd short (by simp)
  | n + 1, x :: xs, short, sorted => by
    have refl : ∀ u, le u u = true := fun u => by simpa using total u u
    have self : ties le x x = true := by simp [ties, refl]
    rw [tieGroups_sorted_cons le total trans x xs sorted]
    refine List.pairwise_cons.mpr ⟨fun h hh a ha hah => ?_, ?_⟩
    · have hx := (List.mem_filter.mp ha).2
      have hr := (List.mem_filter.mp (mem_of_mem_tieGroups _ hh hah)).2
      simp [hx] at hr
    · refine tieGroups_sorted_apart total trans n _ ?_
        (sorted.sublist (List.filter_sublist (p := fun v => !ties le x v)))
      simp only [List.filter_cons, self, Bool.not_true] at short ⊢
      simp only [List.length_cons] at short
      exact Nat.le_trans (List.length_filter_le _ _) (by simpa using short)

/-- For each total and transitive {lit}`le` and list {lit}`l`: the groups of {name}`rankLists` are
apart. For each two groups, the first before the second, no row of the first group is a row of
the second group.
Proof sketch: the insertion sort is sorted ({name}`stableSort_sorted`), so
{name}`tieGroups_sorted_apart` applies. -/
theorem rankLists_apart (total : ∀ x y, (le x y || le y x) = true)
    (trans : ∀ x y z, le x y = true → le y z = true → le x z = true) (l : List α) :
    (rankLists le l).Pairwise (fun g h => ∀ a ∈ g, a ∉ h) :=
  tieGroups_sorted_apart le total trans _ _ (Nat.le_refl _) (stableSort_sorted le trans total l)

/-- For each total and transitive {lit}`le` and all lists {lit}`l` and {lit}`m`: if {lit}`m` is a
permutation of {lit}`l`, then the groups of {name}`rankLists` of {lit}`m` and of {lit}`l` are equal
as bags. ORDER BY gives one ranking for each arrangement of its input.
Proof sketch: both give the one ranking of the bag ({name}`rank_ofList`), and the bags of
{lit}`m` and {lit}`l` are equal. -/
theorem rankLists_perm (total : ∀ x y, (le x y || le y x) = true)
    (trans : ∀ x y z, le x y = true → le y z = true → le x z = true) {l m : List α}
    (p : m.Perm l) : (rankLists le m).map Bag.ofList = (rankLists le l).map Bag.ofList := by
  have hm := rank_ofList le total trans m
  rw [Bag.ofList_eq_iff.mpr p, rank_ofList le total trans l] at hm
  exact ((ND.pure_apply _ _).mp (hm ▸ rfl : (pure _ : ND (Ranked α)) _)).symm
