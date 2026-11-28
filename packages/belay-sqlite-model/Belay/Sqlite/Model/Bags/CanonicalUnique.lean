import Belay.Sqlite.Model.Bags.Canonical

set_option doc.verso true

/-!
# The canonical form is unique

The set of lists that a ranking in canonical form permits determines the ranking. The first
group is the bag of the first {lit}`n` rows of any permitted list, where {lit}`n` is the size of the
group: a smaller {lit}`n` does not determine the bag, because a group with more than one row has
two different rows.
-/

namespace Belay.Sqlite.Model.Bags

namespace Ranked
variable {α : Type}

/-- For each group {lit}`g` in canonical form: {lit}`g` has at least one row.
Proof sketch: a canonical group is one row, or has a row. -/
theorem GroupCanonical.card_pos {g : Bag α} (h : GroupCanonical g) : 0 < g.card := by
  rcases h with h | ⟨a, ha, _⟩
  · omega
  · obtain ⟨l, rfl⟩ := g.exists_ofList
    exact List.length_pos_of_mem ha

/-- For each group {lit}`g`, groups {lit}`gs` and list {lit}`L` that {lit}`g :: gs` permits: the first {lit}`card g`
rows of {lit}`L` are the rows of {lit}`g`.
Proof sketch: a list that {lit}`g :: gs` permits is a list of {lit}`g` followed by a list of
{lit}`gs`, and a list of {lit}`g` has {lit}`card g` rows. -/
theorem first_group_fixed {g : Bag α} {gs : Ranked α} {L : List α} (h : arrange (g :: gs) L) :
    Bag.ofList (L.take g.card) = g := by
  obtain ⟨l₁, h₁, l₂, _, rfl⟩ := h
  rw [List.take_left' (by rw [← h₁]; rfl)]
  exact h₁

/-- For each group {lit}`g` with two different rows, groups {lit}`gs` and number {lit}`k` with
{lit}`0 < k < card g`: there are two lists that {lit}`g :: gs` permits whose first {lit}`k` rows form
different bags.
Proof sketch: write the rows of {lit}`g` as {lit}`a`, {lit}`b` and the rest {lit}`d`, with {lit}`a ≠ b`. One list
starts with {lit}`a`, then {lit}`d`, then {lit}`b`; the other starts with {lit}`b`, then {lit}`d`, then {lit}`a`. Both
continue with one list of {lit}`gs`. Their first {lit}`k` rows are {lit}`a` or {lit}`b` followed by the same {lit}`k - 1`
rows of {lit}`d`, because {lit}`k < card g`, so their bags differ by {lit}`a` and {lit}`b`. -/
theorem first_group_varies {g : Bag α} (gs : Ranked α) (two : ∃ a ∈ g, ∃ b ∈ g, a ≠ b)
    {k : Nat} (pos : 0 < k) (lt : k < g.card) :
    ∃ L₁ L₂, arrange (g :: gs) L₁ ∧ arrange (g :: gs) L₂ ∧
      Bag.ofList (L₁.take k) ≠ Bag.ofList (L₂.take k) := by
  classical
  obtain ⟨l, rfl⟩ := g.exists_ofList
  obtain ⟨a, ha, b, hb, ab⟩ := two
  have hb' : b ∈ l.erase a := (List.mem_erase_of_ne (Ne.symm ab)).mpr hb
  have pl : l.Perm (a :: b :: (l.erase a).erase b) :=
    (List.perm_cons_erase ha).trans ((List.perm_cons_erase hb').cons a)
  generalize (l.erase a).erase b = d at pl
  obtain ⟨m, hm⟩ := arrange_nonempty gs
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  have hk : k' ≤ d.length := by
    have := pl.length_eq
    simp only [Bag.card_ofList] at lt
    simp only [List.length_cons] at this
    omega
  have start (x y : α) : (x :: (d ++ [y]) ++ m).take (k' + 1) = [x] ++ d.take k' := by
    rw [List.cons_append, List.take_succ_cons, List.append_assoc,
      List.take_append_of_le_length hk]
    rfl
  refine ⟨a :: (d ++ [b]) ++ m, b :: (d ++ [a]) ++ m, ⟨a :: (d ++ [b]), ?_, m, hm, rfl⟩,
    ⟨b :: (d ++ [a]), ?_, m, hm, rfl⟩, ?_⟩
  · exact Bag.ofList_eq_iff.mpr (((List.perm_append_singleton b d).cons a).trans pl.symm)
  · exact Bag.ofList_eq_iff.mpr
      ((((List.perm_append_singleton a d).cons b).trans (.swap a b d)).trans pl.symm)
  · intro eq
    rw [start a b, start b a, Bag.ofList_eq_iff, List.perm_append_right_iff,
      List.singleton_perm_singleton] at eq
    exact ab eq

/-- For all rankings {lit}`c` and {lit}`c'` whose groups are in canonical form: if {lit}`c` and {lit}`c'` permit
the same lists, then {lit}`c = c'`.
Proof sketch: induction on {lit}`c`. A ranking with a group permits a nonempty list, so both are
empty or both are not. The first groups have the same size: else the smaller size {lit}`k` fixes
the bag of the first {lit}`k` rows for one ranking but not for the other. Then the first groups
are the bag of the first rows of a common list, and the other groups permit the same
lists. -/
theorem eq_of_arrange_eq_of_canonical : ∀ (c c' : Ranked α), (∀ g ∈ c, GroupCanonical g) →
    (∀ g ∈ c', GroupCanonical g) → c.arrange = c'.arrange → c = c'
  | [], [], _, _, _ => rfl
  | [], g' :: gs', _, hc', same => by
    obtain ⟨L, hL⟩ := arrange_nonempty (g' :: gs')
    have empty : L = [] := (congrFun same L).mpr hL
    have pos := (hc' g' (List.mem_cons_self ..)).card_pos
    rw [← first_group_fixed hL, empty] at pos
    simp at pos
  | g :: gs, [], hc, _, same => by
    obtain ⟨L, hL⟩ := arrange_nonempty (g :: gs)
    have empty : L = [] := (congrFun same L).mp hL
    have pos := (hc g (List.mem_cons_self ..)).card_pos
    rw [← first_group_fixed hL, empty] at pos
    simp at pos
  | g :: gs, g' :: gs', hc, hc', same => by
    have not_less : ∀ (g g' : Bag α) (gs gs' : Ranked α), GroupCanonical g →
        GroupCanonical g' → arrange (g :: gs) = arrange (g' :: gs') → ¬ g.card < g'.card := by
      intro g g' gs gs' cg cg' same lt
      have two : ∃ a ∈ g', ∃ b ∈ g', a ≠ b := cg'.resolve_left (by have := cg.card_pos; omega)
      obtain ⟨L₁, L₂, h₁, h₂, ne⟩ := first_group_varies gs' two cg.card_pos lt
      rw [← same] at h₁ h₂
      exact ne ((first_group_fixed h₁).trans (first_group_fixed h₂).symm)
    have cg := hc g (List.mem_cons_self ..)
    have cg' := hc' g' (List.mem_cons_self ..)
    have size : g.card = g'.card := Nat.le_antisymm
      (Nat.not_lt.mp (not_less g' g gs' gs cg' cg same.symm))
      (Nat.not_lt.mp (not_less g g' gs gs' cg cg' same))
    obtain ⟨L, hL⟩ := arrange_nonempty (g :: gs)
    have hL' : arrange (g' :: gs') L := (congrFun same L).mp hL
    have first : g = g' := calc
      g = Bag.ofList (L.take g.card) := (first_group_fixed hL).symm
      _ = Bag.ofList (L.take g'.card) := by rw [size]
      _ = g' := first_group_fixed hL'
    subst first
    have move (r r' : Ranked α) (same : arrange (g :: r) = arrange (g :: r')) (m : List α)
        (hm : arrange r m) : arrange r' m := by
      obtain ⟨l, hl⟩ := g.arrange_nonempty
      obtain ⟨l', hl', m', hm', e⟩ := (congrFun same (l ++ m)).mp ⟨l, hl, m, hm, rfl⟩
      have len : l.length = l'.length := by rw [← hl] at hl'; exact (Bag.ofList_eq_iff.mp hl').symm.length_eq
      rw [List.append_inj_right e len]
      exact hm'
    have tails : arrange gs = arrange gs' :=
      ND.ext fun m => ⟨move gs gs' same m, move gs' gs same.symm m⟩
    rw [eq_of_arrange_eq_of_canonical gs gs'
      (fun h hh => hc h (List.mem_cons_of_mem _ hh))
      (fun h hh => hc' h (List.mem_cons_of_mem _ hh)) tails]

/-- For all rankings {lit}`r` and {lit}`r'` of a type with decidable equality: {lit}`r` and {lit}`r'` permit the
same lists if and only if their canonical forms are equal.
Proof sketch: the canonical form of a ranking permits the same lists as the ranking
({name}`arrange_canon`). So equal canonical forms permit the same lists; and two rankings that
permit the same lists have canonical forms that permit the same lists, which are equal because their
groups are canonical ({name}`eq_of_arrange_eq_of_canonical`). -/
theorem arrange_eq_iff_canon [DecidableEq α] (r r' : Ranked α) :
    r.arrange = r'.arrange ↔ r.canon = r'.canon :=
  ⟨fun h => eq_of_arrange_eq_of_canonical _ _ (canon_canonical r) (canon_canonical r')
      (by rw [arrange_canon, arrange_canon, h]),
    fun h => by rw [← arrange_canon r, h, arrange_canon]⟩

/-- For each row {lit}`a` and number {lit}`n`: {lit}`n` groups that each hold the one row {lit}`a` permit the
same lists as one group with {lit}`n` copies of {lit}`a`. A comparison of rankings by their data needs
the canonical form.
Proof sketch: by {name}`arrange_eq_iff_canon`, compare the canonical forms: each group of one row is
its own canonical form, and the group of {lit}`n` copies of {lit}`a` splits into {lit}`n` groups of
one row. -/
theorem arrange_replicate_singletons (a : α) (n : Nat) :
    arrange (List.replicate n (Bag.ofList [a])) = arrange [Bag.ofList (List.replicate n a)] := by
  classical
  refine (arrange_eq_iff_canon _ _).mpr ?_
  have one : canonGroup (Bag.ofList [a]) = [Bag.ofList [a]] := by
    simp [canonGroupOfList, allEqual]
  have all : allEqual (List.replicate n a) = true :=
    (allEqual_iff _).mpr fun x hx y hy => (List.eq_of_mem_replicate hx).trans
      (List.eq_of_mem_replicate hy).symm
  have singles : ∀ n, List.flatMap canonGroup (List.replicate n (Bag.ofList [a])) =
      List.replicate n (Bag.ofList [a]) := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih => rw [List.replicate_succ, List.flatMap_cons, one, ih]; rfl
  simp only [canon, List.flatMap_cons, List.flatMap_nil, List.append_nil, canonGroup_ofList,
    canonGroupOfList, all, ite_true, List.map_replicate, singles]

/-- For each row {lit}`a`: two groups {lit}`{a}` and {lit}`{a}` permit the same lists as one group
{lit}`{a, a}`.
Proof sketch: {name}`arrange_replicate_singletons` with two copies. -/
theorem arrange_equal_rows (a : α) :
    arrange [Bag.ofList [a], Bag.ofList [a]] = arrange [Bag.ofList [a, a]] :=
  arrange_replicate_singletons a 2

/-- For each ranking {lit}`r` of a type with decidable equality: the canonical form of the
canonical form of {lit}`r` is the canonical form of {lit}`r`.
Proof sketch: both are in canonical form and permit the lists of {lit}`r` ({name}`arrange_canon`),
so they are equal ({name}`eq_of_arrange_eq_of_canonical`). -/
theorem canon_canon [DecidableEq α] (r : Ranked α) : r.canon.canon = r.canon :=
  eq_of_arrange_eq_of_canonical _ _ (canon_canonical _) (canon_canonical _)
    (by rw [arrange_canon, arrange_canon])

/-- For each ranking {lit}`r` of a type with decidable equality: the bag of all rows of the
canonical form of {lit}`r` is the bag of all rows of {lit}`r`.
Proof sketch: both are the bag of a list that {lit}`r` permits ({name}`arrange_toBag`,
{name}`arrange_canon`). -/
theorem toBag_canon [DecidableEq α] (r : Ranked α) : r.canon.toBag = r.toBag := by
  obtain ⟨l, h⟩ := arrange_nonempty r
  have h' : r.canon.arrange l := by rw [arrange_canon]; exact h
  exact ((Bag.arrange_apply _ _).mp (arrange_toBag h')).symm.trans
    ((Bag.arrange_apply _ _).mp (arrange_toBag h))

/-- For each ranking {lit}`r` of a type with decidable equality: the canonical form of {lit}`r` has
no groups exactly when {lit}`r` has no rows.
Proof sketch: the two rankings have the same rows ({name}`toBag_canon`), and each group of a
canonical form has a row ({name}`GroupCanonical.card_pos`). -/
theorem canon_eq_nil_iff [DecidableEq α] (r : Ranked α) : r.canon = [] ↔ r.toBag.card = 0 := by
  rw [← toBag_canon r]
  constructor
  · intro empty
    rw [empty]
    rfl
  · intro none
    cases canonical : r.canon with
    | nil => rfl
    | cons g gs =>
      have positive := GroupCanonical.card_pos (canon_canonical r g (by rw [canonical]; exact List.mem_cons_self))
      rw [canonical] at none
      simp only [toBag, List.foldr_cons, Bag.card_append] at none
      omega

end Ranked

end Belay.Sqlite.Model.Bags
