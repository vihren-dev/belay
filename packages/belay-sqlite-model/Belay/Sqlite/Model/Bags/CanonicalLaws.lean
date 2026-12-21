module

public import Belay.Sqlite.Model.Bags.Canonical
import Belay.Sqlite.Model.Bags.ArrangeLaws
import Belay.Sqlite.Model.Bags.BagLaws
import all Belay.Sqlite.Model.Bags.Bag
import all Belay.Sqlite.Model.Bags.Canonical
import all Belay.Sqlite.Model.Bags.Ranked

public section

set_option doc.verso true

/-! Laws for canonicalization of tie groups in ranked bags. -/

namespace Belay.Sqlite.Model.Bags

namespace Ranked

section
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

end

/-!
# The canonical form is unique

The set of lists that a ranking in canonical form permits determines the ranking. The first
group is the bag of the first {lit}`n` rows of any permitted list, where {lit}`n` is the size of the
group: a smaller {lit}`n` does not determine the bag, because a group with more than one row has
two different rows.
-/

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

/-!
# Laws of the canonical form

The canonical form keeps the rows of a ranking and is its own canonical form, and it has no group
exactly when the ranking has no row. These laws follow from the uniqueness of the canonical form
({lit}`eq_of_arrange_eq_of_canonical`, in `Bags.CanonicalLaws`).
-/

/-- For every element type with decidable equality, the empty ranking is its own
canonical form. Proof sketch: flatMap on an empty list returns an empty list. -/
theorem canon_nil [DecidableEq α] : canon ([] : Ranked α) = [] := by rfl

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

/-- A single group retains the bag of its rows.
Proof sketch: the fold appends only the empty list to the group. -/
theorem toBag_oneGroup (rows : List α) : toBag [Bag.ofList rows] = Bag.ofList rows := by
  simp only [toBag, List.foldr_cons, List.foldr_nil, Bag.ofList_append, List.append_nil]

end Ranked

/-! Laws for observational equivalence of nondeterministic bag computations. -/

variable {α : Type}

/-- An observable list arranges one of the permitted rankings.
Proof sketch: expand nondeterministic bind in the observation. -/
theorem observe_iff (results : ND (Ranked α)) (rows : List α) :
    observe results rows ↔ ∃ result, results result ∧ result.arrange rows := by rfl

/-- Each query is equivalent to itself, equivalence is symmetric, and it is transitive. -/
theorem equivalent_equivalence : Equivalence (@Equivalent α) :=
  ⟨fun _ => rfl, fun h => h.symm, fun h₁ h₂ => h₁.trans h₂⟩

/-- For each ranking {lit}`r`: the deterministic result {lit}`r` permits the lists that {lit}`r` permits.
Proof sketch: the one result of {lit}`pure r` is {lit}`r`. -/
@[simp] theorem observe_pure (r : Ranked α) : observe (pure r) = r.arrange :=
  ND.ext fun _ => ⟨fun ⟨_, e, h⟩ => e ▸ h, fun h => ⟨r, rfl, h⟩⟩

/-- For all sets of bags {lit}`m₁` and {lit}`m₂`, read as results without ORDER BY: the results are
equivalent if and only if {lit}`m₁ = m₂`. -/
theorem equivalent_unordered (m₁ m₂ : ND (Bag α)) :
    Equivalent (Ranked.ofBag <$> m₁) (Ranked.ofBag <$> m₂) ↔ m₁ = m₂ := by
  have reads (m : ND (Bag α)) (l : List α) :
      observe (Ranked.ofBag <$> m) l ↔ m (Bag.ofList l) := by
    simp only [observe, ND.bind_apply, ND.map_apply, Ranked.ofBag]
    constructor
    · rintro ⟨_, ⟨b, mb, rfl⟩, l', eq, _, rfl, rfl⟩
      rw [List.append_nil, eq]
      exact mb
    · intro mb
      exact ⟨_, ⟨_, mb, rfl⟩, l, rfl, [], rfl, by simp⟩
  constructor
  · intro same
    funext b
    apply propext
    obtain ⟨l, rfl⟩ := Bag.arrange_nonempty b
    show m₁ (Bag.ofList l) ↔ m₂ (Bag.ofList l)
    rw [← reads m₁ l, ← reads m₂ l, congrArg (· l) same]
  · rintro rfl
    rfl

/-- For all rankings {lit}`r` and {lit}`r'` of a type with decidable equality: the deterministic
results {lit}`r` and {lit}`r'` are equivalent if and only if their canonical forms are equal. -/
theorem equivalent_pure_iff [DecidableEq α] (r r' : Ranked α) :
    Equivalent (pure r) (pure r') ↔ r.canon = r'.canon := by
  rw [Equivalent, observe_pure, observe_pure]
  exact Ranked.arrange_eq_iff_canon r r'

/-- For all different rows {lit}`a` and {lit}`b`: the result with the one ranking {lit}`[{a, b}]` and the
result with the two rankings {lit}`[{a}, {b}]` and {lit}`[{b}, {a}]` are equivalent, but the sets of
their canonical forms differ. Equivalence of results with several rankings is not equality
of their sets of canonical forms.
Proof sketch: both results permit exactly the lists {lit}`[a, b]` and {lit}`[b, a]`: the one group
permits the two orders of its rows, and each ranking of two groups of one row permits one
list. The canonical form keeps the group {lit}`{a, b}`, because its rows differ, and keeps both
groups of one row in each ranking of the second result, so {lit}`[{a}, {b}]` is a canonical form of
the second result but not of the first. -/
theorem equivalent_but_canonical_results_differ [DecidableEq α] {a b : α} (ab : a ≠ b) :
    let one : ND (Ranked α) := pure [Bag.ofList [a, b]]
    let two : ND (Ranked α) := fun r =>
      r = [Bag.ofList [a], Bag.ofList [b]] ∨ r = [Bag.ofList [b], Bag.ofList [a]]
    Equivalent one two ∧ (Ranked.canon <$> one) ≠ (Ranked.canon <$> two) := by
  intro one two
  have singles (x y : α) : Ranked.arrange [Bag.ofList [x], Bag.ofList [y]] = pure [x, y] :=
    Ranked.arrange_singletons [x, y]
  refine ⟨ND.ext fun L => ?_, fun same => ?_⟩
  · rw [observe_pure, Ranked.arrange_singleton, Bag.arrange_ofList_iff]
    constructor
    · intro p
      obtain ⟨x, y, rfl⟩ : ∃ x y, L = [x, y] := by
        match L, p.length_eq with
        | [x, y], _ => exact ⟨x, y, rfl⟩
      by_cases hx : x = a
      · rw [hx] at p ⊢
        have hy : y = b := (List.perm_cons a).mp p |> List.perm_singleton.mp |> List.cons.inj |>.1
        refine ⟨_, Or.inl rfl, ?_⟩
        rw [singles, hy]
        rfl
      · have hxb : x = b := by simpa [hx] using p.mem_iff.mp (List.mem_cons_self ..)
        rw [hxb] at p ⊢
        have hy : y = a := (List.perm_cons b).mp (p.trans (.swap b a [])) |>
          List.perm_singleton.mp |> List.cons.inj |>.1
        refine ⟨_, Or.inr rfl, ?_⟩
        rw [singles, hy]
        rfl
    · rintro ⟨r, hr | hr, hL⟩ <;> subst hr <;> rw [singles] at hL <;>
        rw [(ND.pure_apply _ _).mp hL]
      exact .swap a b []
  · have fixed : [Bag.ofList [a], Bag.ofList [b]] =
        Ranked.canon [Bag.ofList [a], Bag.ofList [b]] := by
      simp [Ranked.canon, Ranked.canonGroupOfList, Ranked.allEqual]
    have h := (congrFun same [Bag.ofList [a], Bag.ofList [b]]).mpr ⟨_, Or.inl rfl, fixed⟩
    obtain ⟨r, rfl, e⟩ := h
    have := congrArg (List.map Bag.card) e
    simp [Ranked.canon, Ranked.canonGroupOfList, Ranked.allEqual, ab] at this

end Belay.Sqlite.Model.Bags
