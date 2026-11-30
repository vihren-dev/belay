import Belay.Sqlite.Model.Bags.DistinctPicks

set_option doc.verso true

/-!
# GROUP BY over a bag

{lit}`Bag.groupBy same equivalence b` splits the bag {lit}`b` into its groups: the classes of an
equivalence {lit}`same` that the caller gives, each a non-empty bag. The groups have no order and
no key. A function on bags must give one value for each arrangement of its bag, and the groups
of an arbitrary relation depend on the arrangement, so the definition takes the proof that
{lit}`same` is an equivalence. On the bag of a list, the groups are the rows of the list in the
class of the first row of each class ({name}`Belay.Sqlite.Model.Bags.Bag.firstOfEach`).
-/

namespace Belay.Sqlite.Model.Bags

namespace Bag
variable {α β : Type} (same : α → α → Bool)

/-- For each Boolean comparison {lit}`same` and list {lit}`l` whose rows are each the same as
themselves: the rows that {name}`firstOfEach` keeps are a pick of {lit}`l` ({name}`IsPick`):
- no two kept rows compare true, in list order,
- each kept row is a row of {lit}`l`, and
- for each row {lit}`z` of {lit}`l`, there is a kept row {lit}`w` for which {lit}`same w z` is true.

Proof sketch: the fold invariant {name}`foldl_keepFirst_facts`, applied with an empty initial
list, supplies the three properties of a pick. -/
theorem firstOfEach_isPick (l : List α) (refl : ∀ x ∈ l, same x x = true) :
    IsPick same l (firstOfEach same l) := by
  obtain ⟨pw, mem, -, cov⟩ := foldl_keepFirst_facts same l [] refl .nil
  exact ⟨pw, fun a ha => (mem a ha).resolve_left List.not_mem_nil, cov⟩

/-- For all lists {lit}`l`, {lit}`m` and {lit}`p`: if {lit}`m` is a permutation of {lit}`l` and
{lit}`p` is a pick of {lit}`l`, then {lit}`p` is a pick of {lit}`m`: a pick reads only the members
of the rows. -/
theorem IsPick.perm {l m p : List α} (lm : l.Perm m) (h : IsPick same l p) : IsPick same m p :=
  ⟨h.1, fun a ha => lm.mem_iff.mp (h.2.1 a ha), fun z hz => h.2.2 z (lm.mem_iff.mpr hz)⟩

/-- For each equivalence {lit}`same`, each function {lit}`g` that gives one value on each class, and
all lists {lit}`p`, {lit}`l` and {lit}`q`: if {lit}`p` and {lit}`q` are picks of {lit}`l`, then the
values of {lit}`g` on {lit}`p` are a permutation of its values on {lit}`q`. Two picks keep one row
of each class, so they differ only in the row and the order of each class.
Proof sketch: induction on {lit}`p`. The first row {lit}`x` of {lit}`p` has a row {lit}`w` of
{lit}`q` in its class. The other rows of {lit}`p` and of {lit}`q` are picks of the rows of {lit}`l`
outside the class of {lit}`x`, and {lit}`g x = g w`. -/
theorem pick_map_perm (equivalence : Equivalence fun a b => same a b = true) (g : α → β)
    (keeps : ∀ a b, same a b = true → g a = g b) :
    ∀ (p l q : List α), IsPick same l p → IsPick same l q → (p.map g).Perm (q.map g)
  | [], l, q, ⟨_, _, covp⟩, ⟨_, memq, _⟩ => by
    have empty : q = [] := List.eq_nil_iff_forall_not_mem.mpr fun a ha => by
      obtain ⟨w, hw, _⟩ := covp a (memq a ha)
      exact absurd hw List.not_mem_nil
    simp [empty]
  | x :: ps, l, q, ⟨pwp, memp, covp⟩, ⟨pwq, memq, covq⟩ => by
    have flip : ∀ {a b}, same a b = false → same b a = false := fun {a b} h => by
      cases e : same b a
      · rfl
      · exact absurd (equivalence.symm e) (by simp [h])
    obtain ⟨w, hw, wx⟩ := covq x (memp x (List.mem_cons_self ..))
    obtain ⟨s, t, rfl⟩ := List.append_of_mem hw
    obtain ⟨wfresh, pwst⟩ := List.pairwise_cons.mp ((List.pairwise_middle flip).mp pwq)
    obtain ⟨xfresh, pwps⟩ := List.pairwise_cons.mp pwp
    have outside : ∀ a, same w a = false → same x a = false := fun a h => by
      cases e : same x a
      · rfl
      · exact absurd (equivalence.trans wx e) (by simp [h])
    have restp : IsPick same (l.filter fun z => !same x z) ps := by
      refine ⟨pwps, fun a ha => ?_, fun z hz => ?_⟩
      · simp [memp a (List.mem_cons_of_mem _ ha), xfresh a ha]
      · obtain ⟨zl, zx⟩ := by simpa using hz
        obtain ⟨v, hv, vz⟩ := covp z zl
        rcases List.mem_cons.mp hv with rfl | hv
        · exact absurd vz (by simp [zx])
        · exact ⟨v, hv, vz⟩
    have restq : IsPick same (l.filter fun z => !same x z) (s ++ t) := by
      refine ⟨pwst, fun a ha => ?_, fun z hz => ?_⟩
      · have al : a ∈ l :=
          memq a (List.mem_append.mpr ((List.mem_append.mp ha).imp id (List.mem_cons_of_mem _)))
        simp [al, outside a (wfresh a ha)]
      · obtain ⟨zl, zx⟩ := by simpa using hz
        obtain ⟨v, hv, vz⟩ := covq z zl
        rcases List.mem_append.mp hv with hv | hv
        · exact ⟨v, List.mem_append_left _ hv, vz⟩
        · rcases List.mem_cons.mp hv with rfl | hv
          · exact absurd (equivalence.trans (equivalence.symm wx) vz) (by simp [zx])
          · exact ⟨v, List.mem_append_right _ hv, vz⟩
    have ih := pick_map_perm equivalence g keeps ps _ (s ++ t) restp restq
    rw [List.map_cons, keeps w x wx |>.symm, List.map_append, List.map_cons]
    exact (ih.cons (g w)).trans (by rw [List.map_append]; exact List.perm_middle.symm)

/-- For each equivalence {lit}`same`, all rows {lit}`r` and {lit}`r'` with {lit}`same r r'`, and
each list {lit}`l`: the rows of {lit}`l` in the class of {lit}`r` are the rows in the class of
{lit}`r'`.
Proof sketch: symmetry and transitivity of {lit}`same` make the two filter predicates agree on
each row. -/
theorem filter_same_eq (equivalence : Equivalence fun a b => same a b = true) {r r' : α}
    (h : same r r' = true) (l : List α) : l.filter (same r) = l.filter (same r') :=
  List.filter_congr fun y _ => by
    cases h₁ : same r y <;> cases h₂ : same r' y
    · rfl
    · exact absurd (equivalence.trans h h₂) (by simp [h₁])
    · exact absurd (equivalence.trans (equivalence.symm h) h₁) (by simp [h₂])
    · rfl

/-- The groups of a bag under an equivalence {lit}`same`: one non-empty bag for each class of rows.
A group has no key, and the groups have no order. For example, under {lit}`same` of the last digit,
the bag of {lit}`[1, 11, 2]` has the groups {lit}`{1, 11}` and {lit}`{2}`. Without GROUP BY, an
aggregate query has one group of all rows, also when it has no rows: that is not this function. -/
def groupBy (equivalence : Equivalence fun a b => same a b = true) : Bag α → Bag (Bag α) :=
  Quotient.lift (fun l => ofList ((firstOfEach same l).map fun r => ofList (l.filter (same r))))
    fun l m (p : l.Perm m) => by
      have refl : ∀ x, same x x = true := equivalence.refl
      have g_eq : (fun r => ofList (l.filter (same r))) = fun r => ofList (m.filter (same r)) :=
        funext fun r => ofList_eq_iff.mpr (p.filter _)
      refine ofList_eq_iff.mpr ?_
      rw [g_eq]
      exact pick_map_perm same equivalence _
        (fun a b h => congrArg ofList (filter_same_eq same equivalence h m))
        _ m _ ((firstOfEach_isPick same l fun x _ => refl x).perm same p)
        (firstOfEach_isPick same m fun x _ => refl x)

/-- For each equivalence {lit}`same` and list {lit}`l`: the groups of the bag of {lit}`l` are, for
the first row {lit}`r` of each class of {lit}`l`, the bag of the rows of {lit}`l` in the class of
{lit}`r`.
Proof sketch: the quotient lift on {lit}`ofList l` reduces to its list function by definition. -/
theorem groupBy_ofList (equivalence : Equivalence fun a b => same a b = true) (l : List α) :
    groupBy same equivalence (ofList l) =
      ofList ((firstOfEach same l).map fun r => ofList (l.filter (same r))) := rfl

end Bag

end Belay.Sqlite.Model.Bags
