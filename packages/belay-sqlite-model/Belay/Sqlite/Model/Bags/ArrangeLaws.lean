module

public import Belay.Sqlite.Model.Bags.Bag
public import Belay.Sqlite.Model.Bags.Ranked
import Belay.Sqlite.Model.Bags.BagLaws
import all Belay.Sqlite.Model.Bags.Bag
import all Belay.Sqlite.Model.Bags.Ranked

public section

set_option doc.verso true

/-! Laws for arrangements of unordered bags. -/

namespace Belay.Sqlite.Model.Bags

namespace Bag
variable {α β : Type}

/-- A list arranges a bag exactly when its rows give that bag, for every list
and bag. Proof sketch: unfold {name}`arrange`. -/
theorem arrange_iff (bag : Bag α) (rows : List α) : bag.arrange rows ↔ ofList rows = bag := by rfl

/-- For each bag {lit}`b`: there is at least one arrangement of {lit}`b`.
Proof sketch: each class of the quotient has a list in it ({name}`Quotient.exists_rep`). -/
theorem arrange_nonempty (b : Bag α) : ∃ l, b.arrange l :=
  Quotient.exists_rep b

/-- For each list function {lit}`f` that gives equal results on permutations, and each bag {lit}`b`:
{lit}`f` applied to an arbitrary arrangement of {lit}`b` is deterministic. Its one result is the value
of {lit}`f` on any list of {lit}`b`. Examples are {lit}`count` and the sum of integers without overflow.
SQLite's {lit}`min` and {lit}`max` are examples only when the values that compare equal at the extremum
are identical: under NOCASE, {lit}`max` of {lit}`a` and {lit}`A` depends on the order.
Proof sketch: on the bag of a list {lit}`l`, each arrangement is a permutation of {lit}`l`, so
{lit}`f` gives on it the value of {lit}`f l`; and {lit}`l` itself is an arrangement. -/
theorem map_arrange_of_perm (f : List α → β) (h : ∀ l m, l.Perm m → f l = f m) (b : Bag α) :
    f <$> b.arrange = pure (Quotient.lift f h b) := by
  induction b using induction_on with
  | of_list l =>
    refine ND.ext fun v => ⟨?_, fun eq => ⟨l, rfl, eq⟩⟩
    rintro ⟨m, eq, rfl⟩
    exact h _ _ (ofList_eq_iff.mp eq)

/-- For each function {lit}`f` and all lists {lit}`l` and {lit}`L`: if {lit}`L` is a permutation of {lit}`l.map f`,
then {lit}`L` is the map of a permutation of {lit}`l`.
Proof sketch: induction on the permutation from {lit}`l.map f` to {lit}`L`, for each source list whose
map is the start of the permutation. A step that keeps the first value keeps the first row; a
swap of two values swaps the two rows that map to them, so rows with equal values are never
confused; a composition of two steps composes the permutations of the rows. -/
theorem exists_perm_of_perm_map (f : α → β) {l : List α} {L : List β}
    (p : (l.map f).Perm L) : ∃ l' : List α, l'.Perm l ∧ l'.map f = L := by
  suffices ∀ {L₁ L₂ : List β}, L₁.Perm L₂ →
      ∀ l : List α, l.map f = L₁ → ∃ l' : List α, l'.Perm l ∧ l'.map f = L₂
    from this p l rfl
  intro L₁ L₂ p
  induction p with
  | nil => intro l e; exact ⟨l, .refl _, e⟩
  | cons x _ ih =>
    intro l e
    obtain ⟨y, l₀, rfl, rfl, rfl⟩ := List.map_eq_cons_iff.mp e
    obtain ⟨l₀', p₀, e₀⟩ := ih l₀ rfl
    exact ⟨y :: l₀', p₀.cons y, by simp [e₀]⟩
  | swap x y _ =>
    intro l e
    obtain ⟨b, l₁, rfl, rfl, e₁⟩ := List.map_eq_cons_iff.mp e
    obtain ⟨a, l₀, rfl, rfl, rfl⟩ := List.map_eq_cons_iff.mp e₁
    exact ⟨a :: b :: l₀, .swap b a l₀, rfl⟩
  | trans _ _ ih₁ ih₂ =>
    intro l e
    obtain ⟨l₁, p₁, e₁⟩ := ih₁ l e
    obtain ⟨l₂, p₂, e₂⟩ := ih₂ l₁ e₁
    exact ⟨l₂, p₂.trans p₁, e₂⟩

/-- For each function {lit}`f` and bag {lit}`b`: the arrangements of the mapped bag are the maps of the
arrangements of {lit}`b`. A projection commutes with the choice of an order.
Proof sketch: on the bag of a list {lit}`l`: a permutation of {lit}`l.map f` is the map of a
permutation of {lit}`l` ({name}`exists_perm_of_perm_map`), and the map of a permutation of {lit}`l`
is a permutation of {lit}`l.map f`. -/
theorem arrange_map (f : α → β) (b : Bag α) : (b.map f).arrange = List.map f <$> b.arrange := by
  induction b using induction_on with
  | of_list l =>
    refine ND.ext fun L => ⟨fun eq => ?_, ?_⟩
    · obtain ⟨l', p, rfl⟩ := exists_perm_of_perm_map f (ofList_eq_iff.mp eq).symm
      exact ⟨l', ofList_eq_iff.mpr p, rfl⟩
    · rintro ⟨l', eq, rfl⟩
      exact ofList_eq_iff.mpr ((ofList_eq_iff.mp eq).map f)

/-- For each bag {lit}`b` and list {lit}`l` of {lit}`b`: every member of {lit}`l` is a member of {lit}`b`.
Proof sketch: the bag of the arrangement is {lit}`b`, and the members of the bag of a list are the
members of the list. -/
theorem mem_of_arrange {b : Bag α} {l : List α} (h : b.arrange l) {a : α} (m : a ∈ l) :
    a ∈ b := by
  rw [← (arrange_apply b l).mp h]
  exact m

end Bag

/-! Laws for group-wise arrangements of ranked bags. -/

namespace Ranked

section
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

end

/-! Laws for ranked bags, bag projections, and ranked arrangements. -/

variable {α β : Type}

/-- For each sort order {lit}`o` and ranked rows {lit}`r`: {lit}`r` permits the list of the
samples of its groups in order ({name}`Ranked.arrange`). For example, {lit}`[{2, 1}, {3}]` permits
{lit}`[1, 2, 3]`. Proof sketch: induction on {lit}`r`; the bag of the sample of a group is the
group ({name}`Bag.ofList_sample`). -/
theorem arrange_flatMap_sample (o : SortOrder α) (r : Ranked α) : r.arrange (r.flatMap (·.sample o)) := by
  induction r with
  | nil => rfl
  | cons g gs ih => exact ⟨g.sample o, Bag.ofList_sample o g, _, ih, rfl⟩

/-- For every function and ranking, mapping the ranking maps each group in order.
Proof sketch: reduce the definition of the ranked map. -/
theorem map_groups (f : α → β) (r : Ranked α) : map f r = List.map (Bag.map f) r := by rfl

/-- For each bag {lit}`g`: the ranking with the one group {lit}`g` permits the arrangements of {lit}`g`.
Proof sketch: the only list that the empty ranking permits is the empty list. -/
theorem arrange_singleton (g : Bag α) : arrange [g] = g.arrange :=
  ND.ext fun l => by simp

/-- For all rankings {lit}`r` and {lit}`r'` and each list {lit}`l`: {lit}`r ++ r'` permits {lit}`l` if and only if
{lit}`l` is a list that {lit}`r` permits followed by a list that {lit}`r'` permits.
Proof sketch: induction on {lit}`r`: a list of {lit}`g :: gs ++ r'` is a list of {lit}`g` followed
by a list of {lit}`gs ++ r'`, and the concatenation of lists is associative. -/
theorem arrange_append (r r' : Ranked α) (l : List α) :
    arrange (r ++ r') l ↔ ∃ l₁ l₂, arrange r l₁ ∧ arrange r' l₂ ∧ l = l₁ ++ l₂ := by
  induction r generalizing l with
  | nil => exact ⟨fun h => ⟨[], l, rfl, h, rfl⟩, fun ⟨_, _, e, h, el⟩ => by subst e el; exact h⟩
  | cons g gs ih =>
    simp only [List.cons_append, arrange_cons_apply, ih]
    constructor
    · rintro ⟨a, ha, _, ⟨m₁, m₂, hm₁, hm₂, rfl⟩, rfl⟩
      exact ⟨a ++ m₁, m₂, ⟨a, ha, m₁, hm₁, rfl⟩, hm₂, (List.append_assoc ..).symm⟩
    · rintro ⟨_, m₂, ⟨a, ha, m₁, hm₁, rfl⟩, hm₂, rfl⟩
      exact ⟨a, ha, m₁ ++ m₂, ⟨m₁, m₂, hm₁, hm₂, rfl⟩, List.append_assoc ..⟩

/-- For each ranking {lit}`r`: {lit}`r` permits at least one list.
Proof sketch: induction on {lit}`r`: each group has an arrangement ({name}`Bag.arrange_nonempty`). -/
theorem arrange_nonempty (r : Ranked α) : ∃ l, r.arrange l := by
  induction r with
  | nil => exact ⟨[], rfl⟩
  | cons g gs ih =>
    obtain ⟨l₁, h₁⟩ := g.arrange_nonempty
    obtain ⟨l₂, h₂⟩ := ih
    exact ⟨l₁ ++ l₂, l₁, h₁, l₂, h₂, rfl⟩

/-- For each ranking {lit}`r` and list {lit}`l`: if {lit}`r` permits {lit}`l`, then {lit}`l` is an arrangement of the
bag of all rows of {lit}`r`.
Proof sketch: induction on {lit}`r`: the bag of a list of a group followed by a list of the other
groups is the union of the group and of the other rows. -/
theorem arrange_toBag {r : Ranked α} {l : List α} (h : r.arrange l) : r.toBag.arrange l := by
  induction r generalizing l with
  | nil => rw [(arrange_nil_apply l).mp h]; rfl
  | cons g gs ih =>
    obtain ⟨l₁, h₁, l₂, h₂, rfl⟩ := h
    simp only [Bag.arrange_apply] at h₁ ih ⊢
    rw [← Bag.ofList_append, h₁, ih h₂]
    rfl

/-- For each list of lists {lit}`gs`: the groups of the lists of {lit}`gs`, each as a bag, permit
the concatenation of {lit}`gs`.
Proof sketch: induction on {lit}`gs`: each list is an arrangement of its bag. -/
theorem arrange_map_ofList (gs : List (List α)) : arrange (gs.map Bag.ofList) gs.flatten := by
  induction gs with
  | nil => rfl
  | cons g gs ih => exact ⟨g, rfl, gs.flatten, ih, rfl⟩

/-- For each ranking {lit}`r`, list {lit}`l` and row {lit}`a`: if {lit}`r` permits {lit}`l`, then {lit}`a` is a row of
{lit}`r` if and only if {lit}`a` is in {lit}`l`, and {lit}`r` has as many rows as {lit}`l`. So a fact about the
rows of each permitted list is a fact about the bag of all rows ({name}`toBag`).
Proof sketch: {lit}`l` is an arrangement of the bag of all rows ({name}`arrange_toBag`). -/
theorem mem_toBag_of_arrange {r : Ranked α} {l : List α} (h : r.arrange l) (a : α) :
    (a ∈ r.toBag ↔ a ∈ l) ∧ r.toBag.card = l.length := by
  rw [← (Bag.arrange_apply _ _).mp (arrange_toBag h)]
  exact ⟨Bag.mem_ofList, Bag.card_ofList l⟩

/-- For each ranking {lit}`r` and row {lit}`a` of {lit}`r` (a member of {name}`toBag`): some list
that {lit}`r` permits has {lit}`a`. Then each fact about the rows of each permitted list applies to
{lit}`a`.
Proof sketch: {lit}`r` permits a list ({name}`arrange_nonempty`), which has the rows of
{lit}`r` ({name}`mem_toBag_of_arrange`). -/
theorem exists_arrange_of_mem_toBag {r : Ranked α} {a : α} (h : a ∈ r.toBag) : ∃ l, r.arrange l ∧ a ∈ l := by
  obtain ⟨l, arranged⟩ := arrange_nonempty r
  exact ⟨l, arranged, ((mem_toBag_of_arrange arranged a).1).mp h⟩

/-- For each function {lit}`f` and ranking {lit}`r`: the lists of the mapped ranking are the maps of the
lists of {lit}`r`. A projection commutes with the choice of an order.
Proof sketch: induction on {lit}`r`: for each group, the arrangements of the mapped group are the
maps of its arrangements ({name}`Bag.arrange_map`), and a map of a concatenation is the
concatenation of the maps. -/
theorem arrange_map (f : α → β) (r : Ranked α) :
    (r.map f).arrange = List.map f <$> r.arrange := by
  induction r with
  | nil => exact ND.ext fun l => by simp [map]
  | cons g gs ih =>
    refine ND.ext fun L => ?_
    have hg := congrFun (Bag.arrange_map f g)
    have hgs := congrFun ih
    simp only [map, List.map_cons, arrange_cons_apply, ND.map_apply] at hg hgs ⊢
    constructor
    · rintro ⟨l₁, h₁, l₂, h₂, rfl⟩
      obtain ⟨a, ha, rfl⟩ := (hg l₁).mp h₁
      obtain ⟨m, hm, rfl⟩ := (hgs l₂).mp h₂
      exact ⟨a ++ m, ⟨a, ha, m, hm, rfl⟩, (List.map_append ..).symm⟩
    · rintro ⟨_, ⟨a, ha, m, hm, rfl⟩, rfl⟩
      exact ⟨_, (hg _).mpr ⟨a, ha, rfl⟩, _, (hgs _).mpr ⟨m, hm, rfl⟩, List.map_append ..⟩

end Ranked

end Belay.Sqlite.Model.Bags
