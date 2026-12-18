module

import all Belay.Sqlite.Model.Bags.ArrangeGroups
import all Belay.Sqlite.Model.Bags.Bag
public import Belay.Sqlite.Model.Bags.ArrangeGroups
public import Belay.Sqlite.Model.Bags.Bag

public section

set_option doc.verso true

/-! Laws for group-wise arrangements of ranked bags. -/

namespace Belay.Sqlite.Model.Bags

namespace Ranked
variable {α : Type} [BEq α]

/-- For every list of proposed arrangements and groups, choose the first permutation
of each group or keep the group if there is none. Proof sketch: unfold {name}`arrangeGroups`. -/
theorem arrangeGroups_eq (arrangements groups : List (List α)) :
    arrangeGroups arrangements groups =
      groups.map fun group => (arrangements.find? (·.isPerm group)).getD group := by rfl

/-- For all lists of groups {lit}`groups`: without entries, the groups stay as they are. -/
@[simp] theorem arrangeGroups_nil (groups : List (List α)) :
    arrangeGroups ([] : List (List α)) groups = groups := by
  simp [arrangeGroups]

variable [LawfulBEq α]

/-- For each Boolean equality that agrees with equality, all lists of entries
{lit}`arrangements` and groups {lit}`groups`: each arranged group is a permutation of its group,
in order. The arranged groups have the same bags as the groups.
Proof sketch: a found entry is a permutation of its group ({name}`List.find?_some`), and a group
without an entry stays. -/
theorem arrangeGroups_ofList (arrangements groups : List (List α)) :
    (arrangeGroups arrangements groups).map Bag.ofList = groups.map Bag.ofList := by
  simp only [arrangeGroups, List.map_map]
  refine List.map_congr_left fun group _ => ?_
  show Bag.ofList ((arrangements.find? (·.isPerm group)).getD group) = Bag.ofList group
  cases h : arrangements.find? (·.isPerm group) with
  | none => rfl
  | some found =>
    have perm : found.isPerm group = true :=
      List.find?_some (p := fun x : List α => x.isPerm group) h
    exact Bag.ofList_eq_iff.mpr (List.isPerm_iff.mp perm)

/-- For each Boolean equality that agrees with equality and all lists {lit}`groups` and
{lit}`arrangements` such that
- no group is empty,
- for each two groups, the first before the second, no row of the first group is a row of the
  second group, and
- the entries are one permutation of each group, in order (equal bags, in order):

the groups arranged by the entries are the entries.
Proof sketch: induction on the groups. The first entry is a permutation of the first group. It is
no permutation of a later group: it has a row, which is a row of the first group and not of the
later group. So each later group finds its entry in the rest of the entries. -/
theorem arrangeGroups_self : ∀ (groups arrangements : List (List α)),
    (∀ g ∈ groups, g ≠ []) → groups.Pairwise (fun g h => ∀ a ∈ g, a ∉ h) →
      arrangements.map Bag.ofList = groups.map Bag.ofList →
      arrangeGroups arrangements groups = arrangements
  | [], [], _, _, _ => rfl
  | [], _ :: _, _, _, e | _ :: _, [], _, _, e => by simp at e
  | g :: gs, c :: cs, full, apart, e => by
    simp only [List.map_cons, List.cons.injEq] at e
    have pc : c.Perm g := Bag.ofList_eq_iff.mp e.1
    have rest := arrangeGroups_self gs cs (fun h hh => full h (List.mem_cons_of_mem _ hh))
      (List.pairwise_cons.mp apart).2 e.2
    simp only [arrangeGroups] at rest
    have first : (c :: cs).find? (·.isPerm g) = some c := by
      simp [List.isPerm_iff.mpr pc]
    have cne : c ≠ [] := fun nil => full g (by simp) (List.Perm.nil_eq (nil ▸ pc)).symm
    obtain ⟨a, ha⟩ := List.exists_mem_of_ne_nil c cne
    show ((c :: cs).find? (·.isPerm g)).getD g ::
      gs.map (fun h => ((c :: cs).find? (·.isPerm h)).getD h) = c :: cs
    rw [first, Option.getD_some]
    congr 1
    refine (List.map_congr_left fun h hh => ?_).trans rest
    have skips : c.isPerm h = false := by
      cases hp : c.isPerm h
      · rfl
      · exact absurd ((List.isPerm_iff.mp hp).mem_iff.mp ha)
          ((List.pairwise_cons.mp apart).1 h hh a (pc.mem_iff.mp ha))
    simp [skips]

omit [LawfulBEq α] in
/-- For each Boolean equality, all lists {lit}`arrangements` and {lit}`groups`, and each test
{lit}`keep` that is true on each entry for which {name}`List.isPerm` is true with some group:
the groups arranged by the entries that {lit}`keep` keeps are the groups arranged by all
entries. So the entries for which {name}`List.isPerm` is false with each group can be removed.
Proof sketch: for each group, the first entry for which {name}`List.isPerm` is true with the
group is kept, and the entries before it are false with the group. -/
theorem arrangeGroups_filter (keep : List α → Bool) (arrangements groups : List (List α))
    (keeps : ∀ a ∈ arrangements, ∀ g ∈ groups, a.isPerm g = true → keep a = true) :
    arrangeGroups (arrangements.filter keep) groups = arrangeGroups arrangements groups := by
  simp only [arrangeGroups]
  refine List.map_congr_left fun group hg => ?_
  congr 1
  induction arrangements with
  | nil => rfl
  | cons a rest ih =>
    have ih := ih fun b hb => keeps b (List.mem_cons_of_mem _ hb)
    by_cases hp : a.isPerm group = true
    · simp [keeps a (List.mem_cons_self ..) group hg hp, hp]
    · cases hk : keep a <;> simp [hk, hp, ih]

/-- For each Boolean equality that agrees with equality, list of arrangements and row {lit}`x`:
the one group of the one row {lit}`x` stays as it is. Proof sketch: an arranged group is a
permutation of its group ({name}`arrangeGroups_ofList`), and the only permutation of one row is
the row. -/
theorem arrangeGroups_single {α : Type} [BEq α] [LawfulBEq α] (arrangements : List (List α))
    (x : α) : arrangeGroups arrangements [[x]] = [[x]] := by
  have bags := arrangeGroups_ofList arrangements [[x]]
  simp only [arrangeGroups, List.map_cons, List.map_nil, List.cons.injEq, and_true] at bags ⊢
  exact List.perm_singleton.mp (Bag.ofList_eq_iff.mp bags)

