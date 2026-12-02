import Belay.Sqlite.Model.Bags.Arrange

set_option doc.verso true

/-!
# LIMIT without ORDER BY

{lit}`Bag.take n b` keeps {lit}`n` rows of {lit}`b`. SQLite chooses which ones: the rows are the first {lit}`n`
of an arrangement. The rows can differ from one permitted bag to another, but each has the same
number of rows. A sub-bag of the right size is exactly a possible result ({lit}`take_iff`).
-/

namespace Belay.Sqlite.Model.Bags

namespace Bag
variable {α : Type}

/-- LIMIT without ORDER BY: as many rows as the limit allows. SQLite chooses which ones. For
example, LIMIT 1 on the bag of {lit}`[a, b]` permits the bag of {lit}`[a]` and the bag of {lit}`[b]`. -/
def take (n : Nat) (b : Bag α) : ND (Bag α) := (fun l => ofList (l.take n)) <$> b.arrange

/-- For each limit {lit}`n` and all bags {lit}`b` and {lit}`c`: LIMIT {lit}`n` on {lit}`b` permits {lit}`c` if and only if
{lit}`c` is the bag of the first {lit}`n` rows of an arrangement of {lit}`b`.
Proof sketch: by the definition of {name}`Bag.take`. -/
theorem take_apply (n : Nat) (b c : Bag α) :
    b.take n c ↔ ∃ l, b.arrange l ∧ c = ofList (l.take n) := Iff.rfl

/-- A sub-bag: {lit}`c` is a sub-bag of {lit}`b` when {lit}`b` is the union of {lit}`c` and some bag {lit}`d`. -/
def Sub (c b : Bag α) : Prop := ∃ d, b = c ++ d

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

/-- An aggregate that reads its rows in an order SQLite does not promise, as {lit}`group_concat`
without ORDER BY does. -/
def aggregate {β : Type} (f : List α → β) (b : Bag α) : ND β := f <$> b.arrange

/-- For each list function {lit}`f` that gives equal results on permutations, and each bag {lit}`b`:
the aggregate {lit}`f` of {lit}`b` is deterministic. -/
theorem aggregate_of_perm {β : Type} (f : List α → β) (h : ∀ l m, l.Perm m → f l = f m)
    (b : Bag α) : b.aggregate f = pure (Quotient.lift f h b) :=
  map_arrange_of_perm f h b

end Bag

end Belay.Sqlite.Model.Bags
