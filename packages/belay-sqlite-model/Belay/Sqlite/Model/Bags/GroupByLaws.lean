module

public import Belay.Sqlite.Model.Bags.GroupBy
import Belay.Sqlite.Model.Bags.BagLaws
import all Belay.Sqlite.Model.Bags.Bag
import all Belay.Sqlite.Model.Bags.Distinct
import all Belay.Sqlite.Model.Bags.DistinctPicks
import all Belay.Sqlite.Model.Bags.GroupBy

public section

set_option doc.verso true

/-!
# Laws of GROUP BY over a bag

The groups of {name}`Belay.Sqlite.Model.Bags.Bag.groupBy` are the classes of the rows of the
bag ({lit}`mem_groupBy`), each non-empty ({lit}`card_pos_of_mem_groupBy`). A list function that
splits a list into lists, one for each class, gives the same groups
({lit}`groupBy_eq_of_partition`): an evaluator that groups a list of rows can use this law to show
that its groups are the groups of the bag.
-/

namespace Belay.Sqlite.Model.Bags

namespace Bag
variable {α β : Type} (same : α → α → Bool)

/-- For each equivalence {lit}`same` and list {lit}`l`: the groups of the bag of {lit}`l` are, for
the first row {lit}`r` of each class of {lit}`l`, the bag of the rows of {lit}`l` in the class of
{lit}`r`.
Proof sketch: the quotient lift on {lit}`ofList l` reduces to its list function by definition. -/
theorem groupBy_ofList (equivalence : Equivalence fun a b => same a b = true) (l : List α) :
    groupBy same equivalence (ofList l) =
      ofList ((firstOfEach same l).map fun r => ofList (l.filter (same r))) := by rfl

variable (equivalence : Equivalence fun a b => same a b = true)

/-- For each equivalence {lit}`same`, bag {lit}`b` and bag {lit}`g`: {lit}`g` is a group of {lit}`b`
if and only if {lit}`g` is the bag of the rows of {lit}`b` in the class of some row {lit}`x` of
{lit}`b`.
Proof sketch: on the bag of a list. The first row of a class is a row of the list, and each row
{lit}`x` has the first row of its class, whose class has the rows of the class of {lit}`x`
({name}`filter_same_eq`). -/
theorem mem_groupBy (b g : Bag α) :
    g ∈ groupBy same equivalence b ↔ ∃ x ∈ b, g = b.filter (same x) := by
  induction b using induction_on with
  | of_list l =>
    obtain ⟨_, mem, cov⟩ := firstOfEach_isPick same l fun x _ => equivalence.refl x
    rw [groupBy_ofList, mem_ofList, List.mem_map]
    constructor
    · rintro ⟨r, hr, rfl⟩
      exact ⟨r, mem r hr, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      obtain ⟨w, hw, wx⟩ := cov x hx
      exact ⟨w, hw, congrArg ofList (filter_same_eq same equivalence wx l)⟩

/-- For each equivalence {lit}`same`, bag {lit}`b` and group {lit}`g` of {lit}`b`: {lit}`g` has at
least one row. -/
theorem card_pos_of_mem_groupBy {b g : Bag α} (h : g ∈ groupBy same equivalence b) :
    0 < g.card := by
  obtain ⟨x, hx, rfl⟩ := (mem_groupBy same equivalence b g).mp h
  induction b using induction_on with
  | of_list l =>
    exact List.length_pos_iff_exists_mem.mpr ⟨x, List.mem_filter.mpr ⟨hx, equivalence.refl x⟩⟩

include equivalence in
/-- For each equivalence {lit}`same` and list of lists {lit}`gs` in which each list is non-empty,
the rows of one list are pairwise the same, and the rows of two lists are never the same: the first
rows of the lists are a pick of the concatenation, and the rows of the concatenation in the class of
each first row are its list.
Proof sketch: induction on {lit}`gs`. The rows of the first list are in the class of its first
row, and no other row is; the first rows of the other lists are outside that class. -/
private theorem heads_facts : ∀ gs : List (List α), (∀ G ∈ gs, G ≠ []) →
    (∀ G ∈ gs, ∀ a ∈ G, ∀ b ∈ G, same a b = true) →
    gs.Pairwise (fun G H => ∀ a ∈ G, ∀ b ∈ H, same a b = false) →
    IsPick same gs.flatten (gs.filterMap List.head?) ∧
      (gs.filterMap List.head?).map (fun r => ofList (gs.flatten.filter (same r))) = gs.map ofList
  | [], _, _, _ => ⟨⟨.nil, by simp, by simp⟩, rfl⟩
  | [] :: _, nonempty, _, _ => absurd rfl (nonempty [] (List.mem_cons_self ..))
  | (h :: G) :: rest, nonempty, within, apart => by
    obtain ⟨away, apart'⟩ := List.pairwise_cons.mp apart
    obtain ⟨⟨pw, mem, cov⟩, maps⟩ := heads_facts rest
      (fun H hH => nonempty H (List.mem_cons_of_mem _ hH))
      (fun H hH => within H (List.mem_cons_of_mem _ hH)) apart'
    have inG := within (h :: G) (List.mem_cons_self ..)
    have outside : ∀ a ∈ h :: G, ∀ b ∈ rest.flatten, same a b = false := fun a ha b hb => by
      obtain ⟨H, hH, hb⟩ := List.mem_flatten.mp hb
      exact away H hH a ha b hb
    have flip : ∀ {a b}, same a b = false → same b a = false := fun {a b} e => by
      cases e' : same b a
      · rfl
      · exact absurd (equivalence.symm e') (by simp [e])
    simp only [List.filterMap_cons, List.head?_cons, List.flatten_cons, List.map_cons]
    refine ⟨⟨List.pairwise_cons.mpr
      ⟨fun r hr => outside h (List.mem_cons_self ..) r (mem r hr), pw⟩,
      fun a ha => ?_, fun z hz => ?_⟩, ?_⟩
    · rcases List.mem_cons.mp ha with rfl | ha
      · exact List.mem_append_left _ (List.mem_cons_self ..)
      · exact List.mem_append_right _ (mem a ha)
    · rcases List.mem_append.mp hz with hz | hz
      · exact ⟨h, List.mem_cons_self .., inG h (List.mem_cons_self ..) z hz⟩
      · obtain ⟨w, hw, wz⟩ := cov z hz
        exact ⟨w, List.mem_cons_of_mem _ hw, wz⟩
    · rw [List.filter_append, List.filter_eq_self.mpr (inG h (List.mem_cons_self ..)),
        List.filter_eq_nil_iff.mpr fun b hb => by simp [outside h (List.mem_cons_self ..) b hb],
        List.append_nil, ← maps]
      refine congrArg _ (List.map_congr_left fun r hr => ?_)
      rw [List.filter_append, List.filter_eq_nil_iff.mpr fun a ha => by
        simp [flip (outside a ha r (mem r hr))], List.nil_append]

/-- For each equivalence {lit}`same`, list {lit}`l` and list of lists {lit}`gs` such that
- each list of {lit}`gs` is non-empty,
- the rows of each list of {lit}`gs` are pairwise the same,
- no row of a list of {lit}`gs` is the same as a row of a later list of {lit}`gs`, and
- {lit}`l` is a permutation of the concatenation of {lit}`gs`:

the groups of the bag of {lit}`l` are the bags of the lists of {lit}`gs`.
Proof sketch: the first rows of the lists of {lit}`gs` are a pick of {lit}`l`, as the first rows of
the classes of {lit}`l` are, and both picks give the same classes ({name}`pick_map_perm`). The
class of the first row of a list is that list ({lit}`heads_facts`). -/
theorem groupBy_eq_of_partition (l : List α) (gs : List (List α)) (nonempty : ∀ G ∈ gs, G ≠ [])
    (within : ∀ G ∈ gs, ∀ a ∈ G, ∀ b ∈ G, same a b = true)
    (apart : gs.Pairwise fun G H => ∀ a ∈ G, ∀ b ∈ H, same a b = false)
    (perm : l.Perm gs.flatten) :
    groupBy same equivalence (ofList l) = ofList (gs.map ofList) := by
  obtain ⟨pick, maps⟩ := heads_facts same equivalence gs nonempty within apart
  have g_eq :
      (fun r => ofList (l.filter (same r))) = fun r => ofList (gs.flatten.filter (same r)) :=
    funext fun r => ofList_eq_iff.mpr (perm.filter _)
  rw [groupBy_ofList, g_eq, ← maps]
  exact ofList_eq_iff.mpr (pick_map_perm same equivalence _
    (fun a b h => congrArg ofList (filter_same_eq same equivalence h _)) _ _ _
    ((firstOfEach_isPick same l fun x _ => equivalence.refl x).perm same perm) pick)

end Bag

end Belay.Sqlite.Model.Bags
