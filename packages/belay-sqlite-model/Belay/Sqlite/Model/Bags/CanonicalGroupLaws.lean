module

public import Belay.Sqlite.Model.Bags.Canonical
import Belay.Sqlite.Model.Bags.BagLaws
import Belay.Sqlite.Model.Bags.RankedLaws
import all Belay.Sqlite.Model.Bags.Arrange
import all Belay.Sqlite.Model.Bags.Bag
import all Belay.Sqlite.Model.Bags.Canonical
import all Belay.Sqlite.Model.Bags.ND
import all Belay.Sqlite.Model.Bags.Ranked

public section

set_option doc.verso true

/-! Laws for canonicalization of tie groups in ranked bags. -/

namespace Belay.Sqlite.Model.Bags

namespace Ranked
variable {α : Type} [DecidableEq α]

/-- For each list {lit}`l`: the canonical groups of the bag of {lit}`l` are those of {lit}`l`.
Proof sketch: by definition. -/
@[simp] theorem canonGroup_ofList (l : List α) :
    canonGroup (Bag.ofList l) = canonGroupOfList l := by rfl

/-- For every first group given by a list and every remaining ranking,
{name}`canon` replaces that group by singleton bags if all rows agree and
otherwise keeps it. Proof sketch: unfold the first step of canonicalization. -/
theorem canon_cons_ofList (rows : List α) (rest : Ranked α) :
    canon (Bag.ofList rows :: rest) =
      (if allEqual rows then rows.map fun x => Bag.ofList [x] else [Bag.ofList rows]) ++
        canon rest := by
  simp only [canon, List.flatMap_cons, canonGroup_ofList, canonGroupOfList]

omit [DecidableEq α] in
/-- For each list {lit}`l`: the groups of one row for each row of {lit}`l` permit only {lit}`l`.
Proof sketch: induction on {lit}`l`: a group of one row permits only that row. -/
theorem arrange_singletons (l : List α) : arrange (l.map fun x => Bag.ofList [x]) = pure l := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    refine ND.ext fun L => ?_
    simp [ih, Bag.ofList_eq_iff]

/-- For each group {lit}`g`: the canonical groups of {lit}`g` permit the arrangements of {lit}`g`.
Proof sketch: on the bag of a list {lit}`l`. When all rows of {lit}`l` are equal, the groups of one
row permit only {lit}`l` ({name}`arrange_singletons`), and so does the bag, because each arrangement
of it is {lit}`l` ({name}`eq_of_perm_of_all_equal`). Otherwise the canonical form is the one group. -/
theorem arrange_canonGroup (g : Bag α) : arrange (canonGroup g) = g.arrange := by
  obtain ⟨l, rfl⟩ := g.exists_ofList
  rw [canonGroup_ofList, canonGroupOfList]
  split
  · rename_i h
    rw [arrange_singletons]
    refine ND.ext fun L => ⟨fun e => by rw [(ND.pure_apply _ _).mp e]; rfl, fun e => ?_⟩
    exact (eq_of_perm_of_all_equal ((allEqual_iff l).mp h)
      (Bag.ofList_eq_iff.mp e).symm).symm
  · exact arrange_singleton _

/-- For each ranking {lit}`r`: the canonical form of {lit}`r` permits the same lists as {lit}`r`.
Proof sketch: induction on the groups. The canonical groups of the first group permit its
arrangements ({name}`arrange_canonGroup`), and the arrangements of a concatenation of rankings are
the concatenations of their arrangements ({name}`arrange_append`). -/
theorem arrange_canon (r : Ranked α) : r.canon.arrange = r.arrange := by
  induction r with
  | nil => rfl
  | cons g gs ih =>
    refine ND.ext fun L => ?_
    simp only [canon, List.flatMap_cons] at ih ⊢
    rw [arrange_append]
    simp only [arrange_canonGroup, ih, arrange_cons_apply]
    constructor
    · rintro ⟨l₁, l₂, h₁, h₂, rfl⟩; exact ⟨l₁, h₁, l₂, h₂, rfl⟩
    · rintro ⟨l₁, h₁, l₂, h₂, rfl⟩; exact ⟨l₁, l₂, h₁, h₂, rfl⟩

/-- For each group {lit}`g`: every canonical group of {lit}`g` is in canonical form.
Proof sketch: on the bag of a list: a group of one row is canonical, and the one group of a list
whose rows are not all equal has two different rows. -/
theorem canonGroup_canonical (g : Bag α) : ∀ h ∈ canonGroup g, GroupCanonical h := by
  obtain ⟨l, rfl⟩ := g.exists_ofList
  intro h hh
  rw [canonGroup_ofList, canonGroupOfList] at hh
  split at hh
  · obtain ⟨x, _, rfl⟩ := List.mem_map.mp hh
    exact Or.inl rfl
  · rename_i ne
    rw [List.mem_singleton] at hh
    subst hh
    simp only [allEqual, List.all_eq_true, beq_iff_eq, Classical.not_forall] at ne
    obtain ⟨a, ha, b, hb, ab⟩ := ne
    exact Or.inr ⟨a, ha, b, hb, ab⟩

/-- For each ranking {lit}`r`: every group of the canonical form of {lit}`r` is in canonical form.
Proof sketch: each group of the canonical form is a canonical group of a group of {lit}`r`
({name}`canonGroup_canonical`). -/
theorem canon_canonical (r : Ranked α) : ∀ h ∈ r.canon, GroupCanonical h := by
  intro h hh
  obtain ⟨g, _, hg⟩ := List.mem_flatMap.mp hh
  exact canonGroup_canonical g h hg

end Ranked

end Belay.Sqlite.Model.Bags
