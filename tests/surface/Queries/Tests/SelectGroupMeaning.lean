import SelectGroupSupport

set_option doc.verso true

/-! Finite lists of group outputs used to check the spellings and counts on the example database. -/

namespace SelectGroupCases
open Belay.Sqlite.Model.Bags

variable {α β : Type} (options : α → List (Option β))

/-- The lists that take, for each group in order, one of the options of the group, where an option
can be no row: for no group the empty list, else for each option of the first group the option
before each list of the other groups. -/
def picks (options : α → List (Option β)) : List α → List (List β)
  | [] => [[]]
  | group :: rest =>
    (options group).flatMap fun option => (picks options rest).map (option.toList ++ ·)

/-- For every function of options, groups and choice {lit}`choose` of an option of each group, the
chosen options of the groups, without the groups whose option is no row, are one of {name}`picks`.
Proof sketch: induction on the groups. -/
theorem mem_picks (groups : List α) {choose : α → Option β}
    (chosen : ∀ group ∈ groups, choose group ∈ options group) :
    groups.filterMap choose ∈ picks options groups := by
  induction groups with
  | nil => simp [picks]
  | cons group rest step =>
    simp only [picks, List.mem_flatMap, List.mem_map]
    refine ⟨choose group, chosen group List.mem_cons_self, _,
      step fun other member => chosen other (List.mem_cons_of_mem _ member), ?_⟩
    cases picked : choose group <;> simp [picked]

/-- A permutation of the selected output rows belongs to the enumerated lists if each group's
selection is one of its options. Proof sketch: {name}`mem_picks` includes the chosen rows.
{name}`mem_permutationsOf` includes their arrangement. -/
theorem unorderedList_mem_picks {groups : List α} {rows : List β} {choose : α → Option β}
    (perm : rows.Perm (groups.filterMap choose))
    (chosen : ∀ group ∈ groups, choose group ∈ options group) :
    rows ∈ (picks options groups).flatMap permutationsOf :=
  List.mem_flatMap.mpr ⟨_, mem_picks options _ chosen, mem_permutationsOf.mpr perm⟩

end SelectGroupCases
