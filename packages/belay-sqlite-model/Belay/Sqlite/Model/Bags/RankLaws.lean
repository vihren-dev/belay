module

public import Belay.Sqlite.Model.Bags.Ranked
import Belay.Sqlite.Model.Bags.ArrangeLaws
import Belay.Sqlite.Model.Bags.BagLaws
import all Belay.Sqlite.Model.Bags.Bag
import all Belay.Sqlite.Model.Bags.Ranked

public section

set_option doc.verso true

/-! Laws for partitioning sorted rows into tie groups. -/

namespace Belay.Sqlite.Model.Bags

namespace Ranked
variable {α : Type}

/-- For each {lit}`tie` and list {lit}`l`: the tie groups of {lit}`l`, concatenated, are {lit}`l`.
Proof sketch: induction on {lit}`l`: each step puts the first row in front of the first group or in
a new group before the others. -/
theorem flatten_tieGroups (tie : α → α → Bool) (l : List α) : (tieGroups tie l).flatten = l := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    unfold tieGroups
    split <;> rename_i h <;> rw [h] at ih
    · split <;> simp_all
    · simp_all
    · simp_all

/-- For each {lit}`tie`, row {lit}`y` and list {lit}`rest`: the first tie group of {lit}`y :: rest` starts with
{lit}`y`.
Proof sketch: by the cases of {name}`tieGroups`: the first row joins the first group of the rest or
starts a new group. -/
theorem tieGroups_cons_shape (tie : α → α → Bool) (y : α) (rest : List α) :
    ∃ g gs, tieGroups tie (y :: rest) = (y :: g) :: gs := by
  unfold tieGroups
  split
  · split
    · exact ⟨_, _, rfl⟩
    · exact ⟨[], _, rfl⟩
  · exact ⟨[], _, rfl⟩
  · exact ⟨[], _, rfl⟩

/-- For each {lit}`tie` and all lists {lit}`g` and {lit}`rest`: if {lit}`g` is not empty, all rows of {lit}`g` tie,
and no row of {lit}`g` ties the first row of {lit}`rest`, then {lit}`g` is the first tie group of
{lit}`g ++ rest`, and the other groups are the tie groups of {lit}`rest`.
Proof sketch: induction on {lit}`g`. The last row of {lit}`g` does not tie the first row of
{lit}`rest`, so it starts a new group in front of the groups of {lit}`rest`; each earlier row of
{lit}`g` ties the next one, so it joins that group. -/
theorem tieGroups_append (tie : α → α → Bool) (rest : List α) :
    ∀ g : List α, g ≠ [] → (∀ u ∈ g, ∀ v ∈ g, tie u v = true) →
      (∀ u ∈ g, ∀ v ∈ rest.head?, tie u v = false) →
      tieGroups tie (g ++ rest) = g :: tieGroups tie rest
  | [], ne, _, _ => absurd rfl ne
  | [a], _, _, apart => by
    match rest, apart with
    | [], _ => rfl
    | y :: rest', apart =>
      obtain ⟨g', gs, e⟩ := tieGroups_cons_shape tie y rest'
      rw [List.singleton_append, tieGroups, e]
      simp [apart a (by simp) y (by simp)]
  | a :: b :: g, _, ties, apart => by
    have ih := tieGroups_append tie rest (b :: g) (by simp)
      (fun u hu v hv => ties u (List.mem_cons_of_mem _ hu) v (List.mem_cons_of_mem _ hv))
      (fun u hu v hv => apart u (List.mem_cons_of_mem _ hu) v hv)
    rw [List.cons_append, tieGroups, ih]
    simp [ties a (by simp) b (by simp)]

/-- For each condition {lit}`p` and list {lit}`l`: if along {lit}`l` a row that satisfies {lit}`p` never follows
a row that fails {lit}`p`, then {lit}`l` is the rows that satisfy {lit}`p` followed by the rows that fail
{lit}`p`.
Proof sketch: induction on {lit}`l`. When the first row fails {lit}`p`, no later row satisfies
{lit}`p`, so the first filter is empty and the second keeps all rows. When it satisfies {lit}`p`, it
is the first row of the first filter. -/
theorem eq_filter_append_filter (p : α → Bool) :
    ∀ l : List α, l.Pairwise (fun u v => p v = true → p u = true) →
      l = l.filter p ++ l.filter (fun x => !p x)
  | [], _ => rfl
  | u :: l, h => by
    rw [List.pairwise_cons] at h
    cases hu : p u
    · have none : ∀ v ∈ l, p v = false := fun v hv => by
        cases hv' : p v
        · rfl
        · exact absurd (h.1 v hv hv') (by simp [hu])
      have kept : l.filter p = [] := List.filter_eq_nil_iff.mpr fun v hv => by simp [none v hv]
      have dropped : l.filter (fun x => !p x) = l :=
        List.filter_eq_self.mpr fun v hv => by simp [none v hv]
      simp [hu, kept, dropped]
    · have ih := eq_filter_append_filter p l h.2
      simp only [List.filter_cons, hu, Bool.not_true]
      simpa using ih

variable (le : α → α → Bool)

/-- For each total and transitive {lit}`le`, row {lit}`x` and list {lit}`xs` with {lit}`x :: xs` sorted by {lit}`le`:
the first tie group of {lit}`x :: xs` is the rows that tie {lit}`x`, and the other groups are the tie
groups of the rows that do not tie {lit}`x`.
Proof sketch: in a sorted list the rows that tie the first row form a prefix, because a row
between two rows that tie {lit}`x` also ties {lit}`x`. The rows of the prefix tie each other, and no
row of the prefix ties the first row after it, so {name}`tieGroups_append` applies. -/
theorem tieGroups_sorted_cons (total : ∀ x y, (le x y || le y x) = true)
    (trans : ∀ x y z, le x y = true → le y z = true → le x z = true) (x : α) (xs : List α)
    (sorted : (x :: xs).Pairwise (fun u v => le u v = true)) :
    tieGroups (ties le) (x :: xs) = (x :: xs).filter (ties le x) ::
      tieGroups (ties le) ((x :: xs).filter (fun v => !ties le x v)) := by
  have refl : ∀ u, le u u = true := fun u => by simpa using total u u
  have first : ∀ u ∈ x :: xs, le x u = true := fun u hu => by
    rcases List.mem_cons.mp hu with rfl | hu
    · exact refl u
    · exact (List.pairwise_cons.mp sorted).1 u hu
  have ties_iff : ∀ u v, ties le u v = true ↔ le u v = true ∧ le v u = true := by
    simp [ties]
  have prefix_ties : (x :: xs).Pairwise (fun u v => ties le x v = true → ties le x u = true) :=
    sorted.imp_of_mem fun {u v} hu _ huv hxv => (ties_iff x u).mpr
      ⟨first u hu, trans u v x huv ((ties_iff x v).mp hxv).2⟩
  have split := eq_filter_append_filter (ties le x) (x :: xs) prefix_ties
  have h := tieGroups_append (ties le) ((x :: xs).filter fun v => !ties le x v)
    ((x :: xs).filter (ties le x)) (List.ne_nil_of_mem (a := x) (by simp [ties, refl]))
    (fun u hu v hv => by
      have hu := ((ties_iff x u).mp (List.mem_filter.mp hu).2)
      have hv := ((ties_iff x v).mp (List.mem_filter.mp hv).2)
      exact (ties_iff u v).mpr ⟨trans u x v hu.2 hv.1, trans v x u hv.2 hu.1⟩)
    (fun u hu v hv => by
      have hu := ((ties_iff x u).mp (List.mem_filter.mp hu).2)
      have hv := (List.mem_filter.mp (List.mem_of_mem_head? hv)).2
      cases huv : ties le u v
      · rfl
      · have huv := (ties_iff u v).mp huv
        have : ties le x v = true :=
          (ties_iff x v).mpr ⟨trans x u v hu.1 huv.1, trans v u x huv.2 hu.2⟩
        simp [this] at hv)
  rwa [← split] at h

/-! Laws for ranking bags by a sort order. -/

/-- For each total and transitive {lit}`le` and all lists {lit}`s` and {lit}`t` sorted by {lit}`le`: if {lit}`t` is a
permutation of {lit}`s`, then the tie groups of {lit}`s` and {lit}`t` are equal as bags.
Proof sketch: induction on a bound of the length. The first rows {lit}`x` of {lit}`s` and {lit}`y` of {lit}`t`
tie, so the same rows tie {lit}`x` and {lit}`y`. The first groups are the rows that tie {lit}`x`, a
permutation in {lit}`s` and {lit}`t`. The other groups are the tie groups of the sorted rows that do
not tie {lit}`x`, which are shorter permutations. -/
theorem tieGroups_bags_eq_of_perm (total : ∀ x y, (le x y || le y x) = true)
    (trans : ∀ x y z, le x y = true → le y z = true → le x z = true) :
    ∀ (n : Nat) (s t : List α), s.length ≤ n → s.Pairwise (fun u v => le u v = true) →
      t.Pairwise (fun u v => le u v = true) → s.Perm t →
      (tieGroups (ties le) s).map Bag.ofList = (tieGroups (ties le) t).map Bag.ofList := by
  have refl : ∀ u, le u u = true := fun u => by simpa using total u u
  have ties_iff : ∀ u v, ties le u v = true ↔ le u v = true ∧ le v u = true := by
    simp [ties]
  intro n
  induction n with
  | zero =>
    intro s t hs _ _ p
    obtain rfl := List.length_eq_zero_iff.mp (Nat.le_zero.mp hs)
    rw [← p.nil_eq]
  | succ n ih =>
    intro s t hs ss st p
    match s, t, p with
    | [], _, p => rw [← p.nil_eq]
    | _ :: _, [], p => exact absurd p.eq_nil (List.cons_ne_nil _ _)
    | x :: xs, y :: ys, p =>
      have below (z : α) (w : α) (zs : List α) (sorted : (z :: zs).Pairwise
          (fun u v => le u v = true)) (hw : w ∈ z :: zs) : le z w = true := by
        rcases List.mem_cons.mp hw with rfl | hw
        · exact refl w
        · exact (List.pairwise_cons.mp sorted).1 w hw
      have hxy : ties le x y = true := (ties_iff x y).mpr
        ⟨below x y xs ss (p.mem_iff.mpr (by simp)), below y x ys st (p.mem_iff.mp (by simp))⟩
      have same : ties le y = ties le x := funext fun z => by
        apply Bool.eq_iff_iff.mpr
        have h := (ties_iff x y).mp hxy
        simp only [ties_iff]
        exact ⟨fun ⟨a, b⟩ => ⟨trans x y z h.1 a, trans z y x b h.2⟩,
          fun ⟨a, b⟩ => ⟨trans y x z h.2 a, trans z x y b h.1⟩⟩
      rw [tieGroups_sorted_cons le total trans x xs ss,
        tieGroups_sorted_cons le total trans y ys st, same]
      simp only [List.map_cons]
      congr 1
      · exact Bag.ofList_eq_iff.mpr (p.filter _)
      · refine ih _ _ ?_ (ss.filter _) (st.filter _) (p.filter _)
        have : ties le x x = true := (ties_iff x x).mpr ⟨refl x, refl x⟩
        simp only [List.filter_cons, this, Bool.not_true]
        simp only [List.length_cons] at hs
        exact Nat.le_trans (List.length_filter_le _ _) (by simpa using hs)

/-- For each total and transitive {lit}`le` and each bag {lit}`b`: there is one ranking {lit}`r` such that
{lit}`rank le b` permits only {lit}`r`. The ranking does not depend on the arrangement.
Proof sketch: the ranking of an arrangement is the tie groups of its merge sort. Two arrangements
are permutations of each other, so their sorts are sorted permutations, whose tie groups are equal
as bags ({name}`tieGroups_bags_eq_of_perm`). So the ranking is a function of the bag
({name}`Bag.map_arrange_of_perm`). -/
theorem rank_deterministic (total : ∀ x y, le x y || le y x)
    (trans : ∀ x y z, le x y → le y z → le x z) (b : Bag α) : ∃ r, rank le b = pure r :=
  ⟨_, Bag.map_arrange_of_perm _ (fun l m p =>
    tieGroups_bags_eq_of_perm le total trans _ (l.mergeSort le) (m.mergeSort le) (Nat.le_refl _)
      (List.pairwise_mergeSort trans total l) (List.pairwise_mergeSort trans total m)
      ((List.mergeSort_perm l le).trans (p.trans (List.mergeSort_perm m le).symm))) b⟩

/-- For every list of lists {lit}`gs`: the union of the bags of the lists in {lit}`gs` is the bag of
the concatenation of {lit}`gs`.
Proof sketch: induction on {lit}`gs`. -/
private theorem toBag_ofLists (gs : List (List α)) :
    toBag (gs.map Bag.ofList) = Bag.ofList gs.flatten := by
  induction gs with
  | nil => rfl
  | cons g gs ih => simp only [List.map_cons, toBag, List.foldr_cons] at ih ⊢; rw [ih, Bag.ofList_append]; rfl

/-- For each {lit}`le` and bag {lit}`b`: {lit}`rank le b` gives at least one ranking, and the rows of each
ranking that it gives are exactly the rows of {lit}`b`, with their duplicates. So a reader whose
result is a function of the bag of rows gives the same result with and without ORDER BY. This
says nothing about readers that see the order: a scalar subquery reads its first row (probe
P11), and an outer {lit}`group_concat` can read the order of a FROM subquery (probe P12). The
theorem does not model errors: in SQLite a sort key can fail, and {lit}`le` here is a total
function.
Proof sketch: the tie groups of the sort of an arrangement, one after the other, are the sort
({name}`flatten_tieGroups`), a permutation of the arrangement. So the union of the groups is the
bag. -/
theorem toBag_rank (b : Bag α) : toBag <$> rank le b = pure b := by
  induction b using Bag.induction_on with
  | of_list l =>
    have same (m : List α) (eq : Bag.ofList m = Bag.ofList l) :
        toBag ((tieGroups (ties le) (m.mergeSort le)).map Bag.ofList) = Bag.ofList l := by
      rw [toBag_ofLists, flatten_tieGroups, ← eq]
      exact Quotient.sound (List.mergeSort_perm m le)
    refine ND.ext fun v => ⟨?_, ?_⟩
    · rintro ⟨r, ⟨m, eq, rfl⟩, rfl⟩
      exact same m eq
    · rintro rfl
      exact ⟨_, ⟨l, rfl, rfl⟩, (same l rfl).symm⟩

/-- For each {lit}`le` and bag {lit}`b`: if {lit}`le x y` holds for all rows {lit}`x` and {lit}`y` of {lit}`b`, then the
lists that the ranking permits are the arrangements of {lit}`b`. Every pair of rows ties, so the
ranking of a bag with rows is one group; the ranking of the empty bag has no group and permits
only the empty list.
Proof sketch: when all rows tie, the sort keeps each arrangement, and its tie groups are one group
of all rows, or no group for the empty bag. So each ranking that {lit}`rank` gives permits the
arrangements of {lit}`b`, and only them. -/
theorem rank_arrange_of_all_tie (b : Bag α) (all_tie : ∀ x ∈ b, ∀ y ∈ b, le x y = true) :
    (rank le b >>= arrange) = b.arrange := by
  have key (m : List α) (hm : b.arrange m) :
      arrange ((tieGroups (ties le) (m.mergeSort le)).map Bag.ofList) = b.arrange := by
    have inside := fun x (hx : x ∈ m) => Bag.mem_of_arrange hm hx
    rw [List.mergeSort_of_pairwise (List.pairwise_of_forall_mem_list fun x hx y hy =>
      all_tie x (inside x hx) y (inside y hy))]
    rw [← (Bag.arrange_apply b m).mp hm]
    cases m with
    | nil => exact ND.ext fun l => by simp [tieGroups, Bag.ofList_eq_iff]
    | cons x xs =>
      have h := tieGroups_append (ties le) [] (x :: xs) (by simp)
        (fun u hu v hv => by simp [ties, all_tie u (inside u hu) v (inside v hv),
          all_tie v (inside v hv) u (inside u hu)]) (by simp)
      rw [List.append_nil] at h
      rw [h]
      exact arrange_singleton _
  refine ND.ext fun L => ⟨?_, fun hL => ⟨_, ⟨L, hL, rfl⟩, by rw [key L hL]; exact hL⟩⟩
  rintro ⟨r, ⟨m, hm, rfl⟩, hr⟩
  rwa [key m hm] at hr

/-- For each bag {lit}`b`: with {lit}`le := fun _ _ => true` the lists that the ranking permits are
exactly the arrangements of {lit}`b`. A query without ORDER BY is one tie group.
Proof sketch: {name}`rank_arrange_of_all_tie`: every two rows tie. -/
theorem observe_rank_trivial (b : Bag α) :
    (rank (fun _ _ => true) b >>= arrange) = b.arrange :=
  rank_arrange_of_all_tie _ b fun _ _ _ _ => rfl

/-! Laws for enumerating ranked tie-group lists. -/

/-- For every ordering and row, ranking the singleton list gives one singleton group.
Proof sketch: sorting and grouping leave the only row in place. -/
theorem rankLists_singleton (row : α) : rankLists le [row] = [[row]] := by rfl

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

/-- For each total and transitive {lit}`le`, bound {lit}`n` and list {lit}`s` with at most {lit}`n` rows,
sorted by {lit}`le`, and each list {lit}`L`: if the tie groups of {lit}`s`, each as a bag, permit {lit}`L`, then
{lit}`L` is a permutation of {lit}`s` and is sorted by {lit}`le`. The bound {lit}`n` gives the induction.
Proof sketch: induction on {lit}`n`. The first group is the rows that tie the first row
({name}`tieGroups_sorted_cons`); each of its rows is at most each later row, and the rows of
each group tie each other. -/
private theorem arrange_tieGroups_of_sorted (total : ∀ x y, (le x y || le y x) = true)
    (trans : ∀ x y z, le x y = true → le y z = true → le x z = true) :
    ∀ (n : Nat) (s : List α), s.length ≤ n → s.Pairwise (fun u v => le u v = true) → ∀ L : List α,
      arrange ((tieGroups (ties le) s).map Bag.ofList) L → L.Perm s ∧ L.Pairwise (fun u v => le u v = true)
  | _, [], _, _, L, h => by
    have : L = [] := h
    subst this; exact ⟨.refl _, .nil⟩
  | 0, _ :: _, short, _, _, _ => absurd short (by simp)
  | n + 1, x :: xs, short, sorted, L, h => by
    have refl : ∀ u, le u u = true := fun u => by simpa using total u u
    have ties_iff : ∀ u v, ties le u v = true ↔ le u v = true ∧ le v u = true := by simp [ties]
    rw [tieGroups_sorted_cons le total trans x xs sorted, List.map_cons] at h
    obtain ⟨l₁, h₁, l₂, h₂, rfl⟩ := h
    have rest_sorted := sorted.sublist (List.filter_sublist (p := fun v => !ties le x v))
    have rest_short : ((x :: xs).filter fun v => !ties le x v).length ≤ n := by
      have : ties le x x = true := (ties_iff x x).mpr ⟨refl x, refl x⟩
      simp only [List.filter_cons, this, Bool.not_true] at short ⊢
      simp only [List.length_cons] at short
      exact Nat.le_trans (List.length_filter_le _ _) (by simpa using short)
    obtain ⟨p₂, s₂⟩ := arrange_tieGroups_of_sorted total trans n _ rest_short rest_sorted l₂ h₂
    have p₁ : l₁.Perm ((x :: xs).filter (ties le x)) := Bag.ofList_eq_iff.mp h₁
    have first : ∀ v ∈ x :: xs, le x v = true := fun v hv => by
      rcases List.mem_cons.mp hv with rfl | hv
      · exact refl v
      · exact (List.pairwise_cons.mp sorted).1 v hv
    have tie_of : ∀ u ∈ l₁, ties le x u = true := fun u hu => (List.mem_filter.mp (p₁.mem_iff.mp hu)).2
    have inside : ∀ v ∈ l₂, v ∈ x :: xs := fun v hv => (List.mem_filter.mp (p₂.mem_iff.mp hv)).1
    refine ⟨(p₁.append p₂).trans (List.filter_append_perm _ _), List.pairwise_append.mpr ⟨?_, s₂, ?_⟩⟩
    · exact List.pairwise_of_forall_mem_list fun u hu v hv =>
        trans u x v ((ties_iff x u).mp (tie_of u hu)).2 ((ties_iff x v).mp (tie_of v hv)).1
    · exact fun u hu v hv => trans u x v ((ties_iff x u).mp (tie_of u hu)).2 (first v (inside v hv))

/-- For each total and transitive {lit}`le` and all lists {lit}`l` and {lit}`L`: the groups of
{name}`rankLists`, each as a bag, permit {lit}`L` if and only if {lit}`L` is a permutation of {lit}`l` that is
sorted by {lit}`le`. So ORDER BY permits exactly the sorted orders of the rows.
Proof sketch: a permitted list is a sorted permutation of the sort of {lit}`l`. Conversely, a sorted
permutation {lit}`L` of {lit}`l` is its own sort, so its tie groups are the ranking
({name}`rank_ofList`), and they permit their concatenation, which is {lit}`L`. -/
theorem arrange_rankLists (total : ∀ x y, (le x y || le y x) = true)
    (trans : ∀ x y z, le x y = true → le y z = true → le x z = true) (l L : List α) :
    arrange ((rankLists le l).map Bag.ofList) L ↔ L.Perm l ∧ L.Pairwise (fun u v => le u v = true) := by
  constructor
  · intro h
    obtain ⟨p, s⟩ := arrange_tieGroups_of_sorted le total trans _ _ (Nat.le_refl _)
      (stableSort_sorted le trans total l) L h
    exact ⟨p.trans (stableSort_perm le l), s⟩
  · rintro ⟨p, s⟩
    have eq : (rankLists le l).map Bag.ofList = (tieGroups (ties le) L).map Bag.ofList := by
      have h := rank_ofList le total trans l
      have hL : rank le (Bag.ofList l) ((tieGroups (ties le) (L.mergeSort le)).map Bag.ofList) :=
        ⟨L, Bag.ofList_eq_iff.mpr p, rfl⟩
      rw [h, List.mergeSort_of_pairwise s] at hL
      exact hL.symm
    rw [eq]
    simpa [flatten_tieGroups] using arrange_map_ofList (tieGroups (ties le) L)

end Ranked

end Belay.Sqlite.Model.Bags
