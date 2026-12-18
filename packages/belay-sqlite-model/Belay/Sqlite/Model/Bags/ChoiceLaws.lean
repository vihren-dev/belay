module

public import Belay.Sqlite.Model.Bags.Bag
public import Belay.Sqlite.Model.Bags.Choice
public import Belay.Sqlite.Model.Bags.Ranked
import Belay.Sqlite.Model.Bags.ArrangeLaws
import Belay.Sqlite.Model.Bags.BagLaws
import all Belay.Sqlite.Model.Bags.Bag
import all Belay.Sqlite.Model.Bags.Choice
import all Belay.Sqlite.Model.Bags.Ranked

public section

set_option doc.verso true

/-! Laws for taking prefixes, sub-bags, and aggregate choices over bags. -/

namespace Belay.Sqlite.Model.Bags

namespace Bag
variable {α : Type}

/-- For every bag and aggregate, a result is possible exactly when an arrangement yields it.
Proof sketch: reduce the map of the aggregate over the possible arrangements. -/
theorem aggregate_iff {β : Type} (f : List α → β) (bag : Bag α) (value : β) :
    bag.aggregate f value ↔ ∃ rows, bag.arrange rows ∧ value = f rows := by rfl

/-- For each limit {lit}`n` and all bags {lit}`b` and {lit}`c`: LIMIT {lit}`n` on {lit}`b` permits {lit}`c` if and only if
{lit}`c` is the bag of the first {lit}`n` rows of an arrangement of {lit}`b`.
Proof sketch: by the definition of {name}`Bag.take`. -/
theorem take_apply (n : Nat) (b c : Bag α) :
    b.take n c ↔ ∃ l, b.arrange l ∧ c = ofList (l.take n) := by rfl

/-- For each bag {lit}`b`: {lit}`b` is a sub-bag of itself.
Proof sketch: the rest is the empty bag ({name}`append_nil`). -/
theorem Sub.refl (b : Bag α) : b.Sub b := ⟨ofList [], (append_nil b).symm⟩

/-- For all bags {lit}`e`, {lit}`c` and {lit}`b`: if {lit}`e` is a sub-bag of {lit}`c` and {lit}`c` is a sub-bag of {lit}`b`,
then {lit}`e` is a sub-bag of {lit}`b`.
Proof sketch: the rest of {lit}`e` in {lit}`b` is the union of the two rests ({name}`append_assoc`). -/
theorem Sub.trans {e c b : Bag α} (ec : e.Sub c) (cb : c.Sub b) : e.Sub b := by
  obtain ⟨d, rfl⟩ := ec
  obtain ⟨d', rfl⟩ := cb
  exact ⟨d ++ d', append_assoc e d d'⟩

/-- For each limit {lit}`n` and all bags {lit}`b` and {lit}`c`: {lit}`c` is a possible result of LIMIT {lit}`n` on {lit}`b`
if and only if {lit}`c` is a sub-bag of {lit}`b` with {lit}`min n (card b)` rows.
Proof sketch: an arrangement of {lit}`b` splits at {lit}`n` into its first rows and the rest, so the
bag of the first rows is a sub-bag with {lit}`min n (card b)` rows. Conversely, for a sub-bag
{lit}`c` with the rest {lit}`d`, a list of {lit}`c` followed by a list of {lit}`d` is an arrangement
of {lit}`b`. Its first {lit}`n` rows are the list of {lit}`c`, because {lit}`c` has
{lit}`min n (card b)` rows. -/
theorem take_iff (n : Nat) (b c : Bag α) : b.take n c ↔ c.Sub b ∧ c.card = min n b.card := by
  constructor
  · rintro ⟨l, eq, rfl⟩
    subst eq
    refine ⟨⟨ofList (l.drop n), ?_⟩, ?_⟩
    · rw [ofList_append, List.take_append_drop]
    · simp [List.length_take]
  · rintro ⟨⟨d, rfl⟩, hc⟩
    obtain ⟨lc, rfl⟩ := exists_ofList c
    obtain ⟨ld, rfl⟩ := exists_ofList d
    refine (take_apply ..).mpr ⟨lc ++ ld, rfl, ?_⟩
    simp only [ofList_append, card_ofList, List.length_append] at hc ⊢
    congr 1
    rw [List.take_append, List.take_of_length_le (by omega)]
    rcases (by omega : n ≤ lc.length ∨ ld.length = 0) with short | empty
    · rw [Nat.sub_eq_zero_of_le short, List.take_zero, List.append_nil]
    · rw [List.length_eq_zero_iff.mp empty, List.take_nil, List.append_nil]

/-- For each limit {lit}`n` and bag {lit}`b`:
- LIMIT {lit}`n` on {lit}`b` permits at least one bag;
- each bag that it permits has {lit}`min n (card b)` rows.

The rows can differ from one permitted bag to another, but each has this number of rows.
Proof sketch: each permitted bag has that size by {name}`take_iff`, and the first {lit}`n` rows of a
list of {lit}`b` give a permitted bag. -/
theorem card_take (n : Nat) (b : Bag α) : card <$> b.take n = pure (min n b.card) := by
  refine ND.ext fun v => ⟨?_, ?_⟩
  · rintro ⟨c, hc, rfl⟩
    exact ((take_iff n b c).mp hc).2
  · rintro rfl
    obtain ⟨l, rfl⟩ := exists_ofList b
    refine ⟨_, (take_apply ..).mpr ⟨l, rfl, rfl⟩, ?_⟩
    show min n l.length = (l.take n).length
    simp

/-- For each limit {lit}`n` and bag {lit}`b` with at most {lit}`n` rows: LIMIT {lit}`n` keeps all rows of {lit}`b`,
and the result is deterministic. -/
theorem take_of_card_le {n : Nat} {b : Bag α} (h : b.card ≤ n) : b.take n = pure b := by
  refine ND.ext fun c => ?_
  rw [take_apply, ND.pure_apply]
  constructor
  · rintro ⟨l, eq, rfl⟩
    subst eq
    rw [List.take_of_length_le h]
  · rintro rfl
    obtain ⟨l, rfl⟩ := exists_ofList c
    exact ⟨l, rfl, by rw [List.take_of_length_le h]⟩

/-- For all limits {lit}`m` and {lit}`n` and each bag {lit}`b`: LIMIT {lit}`n` on a result of LIMIT {lit}`m` permits
the same bags as one LIMIT {lit}`min n m`. -/
theorem take_take (m n : Nat) (b : Bag α) :
    (b.take m >>= Bag.take n) = b.take (min n m) := by
  refine ND.ext fun e => ?_
  simp only [ND.bind_apply, take_iff]
  constructor
  · rintro ⟨c, ⟨hcb, hc⟩, hec, he⟩
    exact ⟨hec.trans hcb, by rw [he, hc]; omega⟩
  · rintro ⟨⟨d, rfl⟩, he⟩
    obtain ⟨ld, rfl⟩ := exists_ofList d
    simp only [card_append, card_ofList] at he ⊢
    refine ⟨e ++ ofList (ld.take (min m (e.card + ld.length) - e.card)),
      ⟨⟨ofList (ld.drop (min m (e.card + ld.length) - e.card)), ?_⟩, ?_⟩,
      ⟨ofList (ld.take (min m (e.card + ld.length) - e.card)), rfl⟩, ?_⟩
    · rw [append_assoc, ofList_append, List.take_append_drop]
    · simp only [card_append, card_ofList, List.length_take]
      omega
    · simp only [card_append, card_ofList, List.length_take]
      omega

/-- There is a bag {lit}`b` of numbers and a condition {lit}`p` such that a filter by {lit}`p` after LIMIT 1
permits other bags than LIMIT 1 after the filter. WHERE and LIMIT do not commute. -/
theorem filter_take_not_comm :
    ∃ (b : Bag Nat) (p : Nat → Bool), (Bag.filter p <$> b.take 1) ≠ (b.filter p).take 1 := by
  refine ⟨ofList [1, 2], (· == 1), fun same => ?_⟩
  have left : (Bag.filter (· == 1) <$> (ofList [1, 2]).take 1) (ofList []) :=
    ⟨ofList [2], (take_apply ..).mpr ⟨[2, 1], ofList_eq_iff.mpr (.swap 1 2 []), rfl⟩, rfl⟩
  rw [same, take_iff] at left
  exact absurd left.2 (by decide)

/-- For each list function {lit}`f` that gives equal results on permutations, and each bag {lit}`b`:
the aggregate {lit}`f` of {lit}`b` is deterministic. -/
theorem aggregate_of_perm {β : Type} (f : List α → β) (h : ∀ l m, l.Perm m → f l = f m)
    (b : Bag α) : b.aggregate f = pure (Quotient.lift f h b) :=
  map_arrange_of_perm f h b

end Bag

/-! Laws for offset-and-limit list slices. -/

variable {α : Type}

/-- For every offset and list, a window without a limit drops just the offset.
Proof sketch: reduce the branch for an absent limit. -/
theorem slice_none (skip : Nat) (items : List α) : slice skip none items = items.drop skip := by rfl

/-- For every offset, limit and list, take the limit after dropping the offset.
Proof sketch: reduce the branch for a present limit. -/
theorem slice_some (skip keep : Nat) (items : List α) :
    slice skip (some keep) items = (items.drop skip).take keep := by rfl

/-- For each window and all lists {lit}`l` and {lit}`m`: if {lit}`l` has at most {lit}`skip` rows, then the slice
of {lit}`l ++ m` is the slice of {lit}`m` with {lit}`skip - l.length` rows skipped.
Proof sketch: OFFSET {lit}`skip` drops all of {lit}`l` and {lit}`skip - l.length` rows of {lit}`m`
({name}`List.drop_append`); the limit then applies to the rest of {lit}`m`. -/
theorem slice_append_of_length_le (skip : Nat) (keep : Option Nat) {l : List α} (m : List α)
    (h : l.length ≤ skip) : slice skip keep (l ++ m) = slice (skip - l.length) keep m := by
  have d : (l ++ m).drop skip = m.drop (skip - l.length) := by
    rw [List.drop_append, List.drop_of_length_le h, List.nil_append]
  cases keep <;> simp only [slice, d]

/-- For each offset {lit}`skip` and all lists {lit}`l` and {lit}`m`: if {lit}`l` has at least {lit}`skip` rows, then
OFFSET {lit}`skip` without LIMIT on {lit}`l ++ m` is the last {lit}`l.length - skip` rows of {lit}`l`, then {lit}`m`.
Proof sketch: OFFSET {lit}`skip` drops rows of {lit}`l` only, and without LIMIT the rest is kept. -/
theorem slice_none_append (skip : Nat) {l : List α} (m : List α) (h : skip ≤ l.length) :
    slice skip none (l ++ m) = (l.drop skip).take (l.length - skip) ++ m := by
  rw [slice, List.drop_append_of_le_length h, List.take_of_length_le (by simp)]

/-- For each offset {lit}`skip`, limit {lit}`k` and all lists {lit}`l` and {lit}`m`: if {lit}`l` has at least {lit}`skip`
rows, then the slice of {lit}`l ++ m` is a slice of {lit}`l` with {lit}`j = min k (l.length - skip)` rows,
then the first {lit}`k - j` rows of {lit}`m`.
Proof sketch: OFFSET {lit}`skip` drops rows of {lit}`l` only. LIMIT {lit}`k` then takes {lit}`j`
rows of the rest of {lit}`l` and {lit}`k - j` rows of {lit}`m` ({name}`List.take_append`). -/
theorem slice_some_append (skip k : Nat) {l : List α} (m : List α) (h : skip ≤ l.length) :
    slice skip (some k) (l ++ m) = (l.drop skip).take (min k (l.length - skip)) ++
      slice 0 (some (k - min k (l.length - skip))) m := by
  simp only [slice, List.drop_append_of_le_length h, List.take_append, List.drop_zero,
    List.length_drop]
  congr 1
  · exact List.take_eq_take_iff.mpr (by simp only [List.length_drop]; omega)
  · congr 1; omega

namespace Bag

/-- For each bag {lit}`g` and all numbers {lit}`skip` and {lit}`j` with {lit}`skip + j ≤ card g`: a list {lit}`l₁` is
an arrangement of a possible result of LIMIT {lit}`j` on {lit}`g` if and only if {lit}`l₁` is the slice of
{lit}`j` rows after {lit}`skip` rows of an arrangement of {lit}`g`.
Proof sketch: from a list {lit}`l₁` of a sub-bag, build an arrangement of {lit}`g` that has {lit}`skip`
other rows, then {lit}`l₁`, then the remaining rows. Conversely, a middle slice of an arrangement
is the start of the arrangement that moves the slice to the front. -/
theorem take_bind_arrange (g : Bag α) (skip j : Nat) (fits : skip + j ≤ g.card)
    (l₁ : List α) :
    (g.take j >>= Bag.arrange) l₁ ↔ ∃ l, g.arrange l ∧ l₁ = (l.drop skip).take j := by
  obtain ⟨l₀, rfl⟩ := exists_ofList g
  simp only [card_ofList] at fits
  constructor
  · rintro ⟨_, ⟨l, hl, rfl⟩, h₁⟩
    have pl := ofList_eq_iff.mp hl
    have p₁ := ofList_eq_iff.mp h₁
    have hlen : l.length = l₀.length := pl.length_eq
    have h1len : l₁.length = j := by rw [p₁.length_eq, List.length_take]; omega
    have hA : ((l.drop j).take skip).length = skip := by simp; omega
    refine ⟨(l.drop j).take skip ++ l₁ ++ (l.drop j).drop skip, ofList_eq_iff.mpr ?_, ?_⟩
    · calc List.Perm ((l.drop j).take skip ++ l₁ ++ (l.drop j).drop skip)
            (l₁ ++ (l.drop j).take skip ++ (l.drop j).drop skip) :=
            List.perm_append_comm.append_right _
          _ = l₁ ++ l.drop j := by rw [List.append_assoc, List.take_append_drop]
          List.Perm _ (l.take j ++ l.drop j) := p₁.append_right _
          _ = l := List.take_append_drop j l
          List.Perm _ l₀ := pl
    · rw [List.append_assoc, List.drop_left' hA, List.take_left' h1len]
  · rintro ⟨l, hl, rfl⟩
    have hlen : l.length = l₀.length := (ofList_eq_iff.mp hl).length_eq
    have hM : ((l.drop skip).take j).length = j := by simp; omega
    refine ⟨ofList ((l.drop skip).take j), (take_apply ..).mpr ⟨(l.drop skip).take j ++
      (l.take skip ++ (l.drop skip).drop j), ofList_eq_iff.mpr ?_, ?_⟩, rfl⟩
    · calc List.Perm ((l.drop skip).take j ++ (l.take skip ++ (l.drop skip).drop j))
            (l.take skip ++ ((l.drop skip).take j ++ (l.drop skip).drop j)) :=
            List.perm_append_comm_assoc _ _ _
          _ = l := by rw [List.take_append_drop, List.take_append_drop]
          List.Perm _ l₀ := ofList_eq_iff.mp hl
    · rw [List.take_left' hM]

/-! Laws for enumerating fixed-length sublists and sub-bags. -/

/-- For each number {lit}`k` and all lists {lit}`l` and {lit}`m`: {lit}`m` is in
{lit}`sublistsOfLength k l` if and only if {lit}`m` is a sublist of {lit}`l` with {lit}`k` rows.
Proof sketch: induction on {lit}`k` and {lit}`l`. A sublist of {lit}`x :: xs` either starts with
{lit}`x` and continues with a sublist of {lit}`xs`, or is a sublist of {lit}`xs`, which has at
most as many rows as {lit}`xs`. -/
theorem mem_sublistsOfLength : ∀ (k : Nat) (l m : List α),
    m ∈ sublistsOfLength k l ↔ m.Sublist l ∧ m.length = k
  | 0, l, m => by
    simp only [sublistsOfLength, List.mem_singleton, List.length_eq_zero_iff]
    exact ⟨fun e => ⟨e ▸ List.nil_sublist l, e⟩, And.right⟩
  | k + 1, [], m => by
    simp only [sublistsOfLength, List.not_mem_nil, List.sublist_nil, false_iff, not_and]
    rintro rfl
    simp
  | k + 1, x :: xs, m => by
    have later : m ∈ (if xs.length ≤ k then [] else sublistsOfLength (k + 1) xs) ↔
        m.Sublist xs ∧ m.length = k + 1 := by
      split
      · simp only [List.not_mem_nil, false_iff, not_and]
        intro s len
        have := s.length_le
        omega
      · exact mem_sublistsOfLength (k + 1) xs m
    simp only [sublistsOfLength, List.mem_append, List.mem_map, mem_sublistsOfLength k xs, later]
    constructor
    · rintro (⟨m', ⟨s, len⟩, rfl⟩ | ⟨s, len⟩)
      · exact ⟨s.cons_cons x, by simp [len]⟩
      · exact ⟨s.cons x, len⟩
    · rintro ⟨s, len⟩
      cases s with
      | cons _ s => exact Or.inr ⟨s, len⟩
      | cons_cons _ s => exact Or.inl ⟨_, ⟨s, by simpa using len⟩, rfl⟩

/-- For each list {lit}`l`: the sublists of {lit}`l` with all its rows are {lit}`l` alone.
Proof sketch: induction on {lit}`l`; the guard skips the branch without the first row. -/
theorem sublistsOfLength_length : ∀ l : List α, sublistsOfLength l.length l = [l]
  | [] => rfl
  | x :: xs => by simp [sublistsOfLength, sublistsOfLength_length xs]

/-- For each decision of equality of bags, limit {lit}`n`, list {lit}`l` and bag {lit}`c`: {lit}`c` is in
{lit}`subBagsOf n l` if and only if LIMIT {lit}`n` on the bag of {lit}`l` permits {lit}`c`.
Proof sketch: by {name}`take_iff`, LIMIT permits the sub-bags with {lit}`min n l.length` rows. A
sublist of {lit}`l` and the rest of {lit}`l` make up {lit}`l`, so its bag is a sub-bag. Conversely, the
rows of a sub-bag are a permutation of a sublist of {lit}`l` ({name}`List.exists_perm_sublist`). -/
theorem mem_subBagsOf [DecidableEq (Bag α)] (n : Nat) (l : List α) (c : Bag α) :
    c ∈ subBagsOf n l ↔ (ofList l).take n c := by
  rw [subBagsOf, List.mem_eraseDups, List.mem_map, take_iff]
  simp only [mem_sublistsOfLength, card_ofList]
  constructor
  · rintro ⟨m, ⟨s, len⟩, rfl⟩
    obtain ⟨d, p⟩ := s.exists_perm_append
    exact ⟨⟨ofList d, by rw [ofList_append]; exact ofList_eq_iff.mpr p⟩, by simp [len]⟩
  · rintro ⟨⟨d, e⟩, len⟩
    obtain ⟨lc, rfl⟩ := exists_ofList c
    obtain ⟨ld, rfl⟩ := exists_ofList d
    rw [ofList_append, ofList_eq_iff] at e
    obtain ⟨m, pm, sm⟩ := List.exists_perm_sublist (List.sublist_append_left lc ld) e.symm
    exact ⟨m, ⟨sm, by rw [pm.length_eq]; simpa using len⟩, ofList_eq_iff.mpr pm⟩

/-- For each decision of equality of bags and list {lit}`l`: LIMIT with as many rows as
{lit}`l` has one result, the bag of {lit}`l`. Proof sketch: the one sublist with all the rows
({name}`sublistsOfLength_length`). -/
theorem subBagsOf_length [DecidableEq (Bag α)] (l : List α) : subBagsOf l.length l = [ofList l] := by
  simp only [subBagsOf, Nat.min_self, sublistsOfLength_length, List.map_cons, List.map_nil]
  rfl

/-!
# Laws of GROUP BY over a bag

The groups of {name}`Belay.Sqlite.Model.Bags.Bag.groupBy` are the classes of the rows of the
bag ({lit}`mem_groupBy`), each non-empty ({lit}`card_pos_of_mem_groupBy`). A list function that
splits a list into lists, one for each class, gives the same groups
({lit}`groupBy_eq_of_partition`): an evaluator that groups a list of rows can use this law to show
that its groups are the groups of the bag.
-/

variable {β : Type} (same : α → α → Bool)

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
