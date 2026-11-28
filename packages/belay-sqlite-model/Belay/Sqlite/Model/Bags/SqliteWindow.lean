import Belay.Sqlite.Model.Bags.Window

set_option doc.verso true

/-!
# SQLite's integer LIMIT and OFFSET

In SQLite, LIMIT and OFFSET are integers. A negative LIMIT means no limit, and a negative
OFFSET means no offset. The adapters {lit}`sqliteLimit` and {lit}`sqliteOffset` map them to the
arguments of {name}`Belay.Sqlite.Model.Bags.Ranked.window`. Each permitted window has the same number of rows, also when
its rows can differ ({lit}`card_window_sqlite`). Without ORDER BY, the rows of the window can be any
sub-bag of that size ({lit}`window_sqlite_ofBag_iff`).
-/

namespace Belay.Sqlite.Model.Bags
variable {α : Type}

/-- SQLite's LIMIT: a negative limit means no limit. For example, LIMIT -1 gives {lit}`none` and
LIMIT 5 gives {lit}`some 5`. -/
def sqliteLimit (limit : Int) : Option Nat := if limit < 0 then none else some limit.toNat

/-- SQLite's OFFSET: a negative offset means 0. For example, OFFSET -3 gives 0. -/
def sqliteOffset (offset : Int) : Nat := offset.toNat

/-- The number of rows that OFFSET {lit}`skip` and LIMIT {lit}`keep` take from {lit}`n` rows. -/
def sliceCount (skip : Nat) : Option Nat → Nat → Nat
  | none, n => n - skip
  | some k, n => min k (n - skip)

/-- For each window and list {lit}`l`: the slice of {lit}`l` has {lit}`sliceCount skip keep l.length`
rows.
Proof sketch: by the cases of {lit}`keep`: the lengths of {name}`List.drop` and {name}`List.take`. -/
theorem length_slice (skip : Nat) (keep : Option Nat) (l : List α) :
    (slice skip keep l).length = sliceCount skip keep l.length := by
  cases keep <;> simp [slice, sliceCount]

namespace Ranked

/-- For each ranking {lit}`w` and list {lit}`L` that {lit}`w` permits: {lit}`w` has {lit}`L.length` rows.
Proof sketch: the list is an arrangement of the union of the groups ({name}`arrange_toBag`), and an
arrangement of a bag has as many rows as the bag. -/
theorem card_toBag_of_arrange {w : Ranked α} {L : List α} (h : w.arrange L) :
    w.toBag.card = L.length := by
  rw [← (Bag.arrange_apply _ _).mp (arrange_toBag h)]
  rfl

/-- For each offset {lit}`skip`, limit {lit}`keep` and ranking {lit}`r`, where {lit}`card r` is the number of
rows of all groups of {lit}`r`:
- the window of {lit}`r` permits at least one ranking;
- each ranking that it permits has {lit}`sliceCount skip keep (card r)` rows.

The rows can differ from one permitted ranking to another, but each has this number of rows.
Proof sketch: the lists that the window permits are the slices of the lists that {lit}`r` permits
({name}`window_arrange`). A ranking has as many rows as each list that it permits, and each
ranking permits a list. -/
theorem card_window (skip : Nat) (keep : Option Nat) (r : Ranked α) :
    (fun w => w.toBag.card) <$> r.window skip keep = pure (sliceCount skip keep r.toBag.card) := by
  have law := congrFun (window_arrange skip keep r)
  refine ND.ext fun v => ⟨?_, ?_⟩
  · rintro ⟨w, hw, rfl⟩
    obtain ⟨L, hL⟩ := arrange_nonempty w
    obtain ⟨L₀, hL₀, e⟩ := (law L).mp ⟨w, hw, hL⟩
    have e' : L = slice skip keep L₀ := e
    show w.toBag.card = sliceCount skip keep r.toBag.card
    rw [card_toBag_of_arrange hL, card_toBag_of_arrange hL₀, e', length_slice]
  · rintro rfl
    obtain ⟨L₀, hL₀⟩ := arrange_nonempty r
    obtain ⟨w, hw, hL⟩ := (law _).mpr ⟨L₀, hL₀, rfl⟩
    refine ⟨w, hw, ?_⟩
    show sliceCount skip keep r.toBag.card = w.toBag.card
    rw [card_toBag_of_arrange hL, card_toBag_of_arrange hL₀, length_slice]

/-- For all integers {lit}`offset` and {lit}`limit` and each ranking {lit}`r`, under SQLite's OFFSET
{lit}`offset` and LIMIT {lit}`limit`:
- the window of {lit}`r` permits at least one ranking;
- each ranking that it permits has this number of rows: for a negative limit, the number of
  rows after the offset, {lit}`card r - max offset 0`; otherwise the smaller of the limit and
  that number.

Proof sketch: {name}`card_window` with SQLite's values ({name}`sqliteOffset`, {name}`sqliteLimit`). -/
theorem card_window_sqlite (offset limit : Int) (r : Ranked α) :
    (fun w => w.toBag.card) <$> r.window (sqliteOffset offset) (sqliteLimit limit) =
      pure (if limit < 0 then r.toBag.card - offset.toNat
        else min limit.toNat (r.toBag.card - offset.toNat)) := by
  rw [card_window]
  unfold sqliteLimit sqliteOffset
  split <;> rfl

/-- For all integers {lit}`offset` and {lit}`limit` and each bag {lit}`b` without ORDER BY, under SQLite's
OFFSET {lit}`offset` and LIMIT {lit}`limit`:
- the window of {lit}`b` permits at least one ranking;
- each ranking that it permits has this number of rows: {lit}`card b - max offset 0` for a
  negative limit, else the smaller of the limit and that number.

Proof sketch: {name}`card_window_sqlite`; the one group of {lit}`b` has the rows of {lit}`b`. -/
theorem card_window_sqlite_ofBag (offset limit : Int) (b : Bag α) :
    (fun w => w.toBag.card) <$> (ofBag b).window (sqliteOffset offset) (sqliteLimit limit) =
      pure (if limit < 0 then b.card - offset.toNat
        else min limit.toNat (b.card - offset.toNat)) := by
  have one : (ofBag b).toBag = b := Bag.append_nil b
  rw [card_window_sqlite, one]

/-- For each offset {lit}`skip`, limit {lit}`keep` and all bags {lit}`b` and {lit}`c`: a window of the bag {lit}`b`
without ORDER BY can have the rows {lit}`c` if and only if {lit}`c` is a sub-bag of {lit}`b` with
{lit}`sliceCount skip keep (card b)` rows. OFFSET and LIMIT without ORDER BY keep any sub-bag of
that size of the rows.
Proof sketch: by the cases of {name}`window` on one group. When the offset skips the group or the
limit is 0, the window has no group, its rows are the empty bag, and the count is 0; the
empty bag is the only sub-bag with no rows. In the other cases the window is one group, a
result of {name}`Bag.take` with the count as its limit, and {name}`Bag.take_iff` says that such a result is
a sub-bag with that number of rows. -/
theorem window_ofBag_iff (skip : Nat) (keep : Option Nat) (b c : Bag α) :
    (toBag <$> (ofBag b).window skip keep) c ↔ c.Sub b ∧ c.card = sliceCount skip keep b.card := by
  have empty (zero : sliceCount skip keep b.card = 0) :
      c = Bag.ofList [] ↔ c.Sub b ∧ c.card = sliceCount skip keep b.card := by
    rw [zero]
    constructor
    · rintro rfl
      exact ⟨⟨b, (Bag.nil_append b).symm⟩, rfl⟩
    · rintro ⟨_, h⟩
      obtain ⟨l, rfl⟩ := Bag.exists_ofList c
      rw [Bag.card_ofList, List.length_eq_zero_iff] at h
      rw [h]
  have kept (n : Nat) (count : min n b.card = sliceCount skip keep b.card) :
      (∃ k, b.take n k ∧ c = toBag [k]) ↔ c.Sub b ∧ c.card = sliceCount skip keep b.card := by
    have one (k : Bag α) : toBag [k] = k := Bag.append_nil k
    rw [← count]
    constructor
    · rintro ⟨k, hk, e⟩
      rw [e, one]
      exact (Bag.take_iff n b k).mp hk
    · intro h
      exact ⟨c, (Bag.take_iff n b c).mpr h, (one c).symm⟩
  unfold ofBag window
  split
  · rename_i short
    simp only [window, ND.map_apply, ND.pure_apply, exists_eq_left]
    refine empty ?_
    cases keep <;> simp [sliceCount] <;> omega
  · rename_i long
    cases keep with
    | none =>
      refine Iff.trans ?_ (kept (b.card - skip) (by simp [sliceCount]))
      simp only [ND.map_apply, ND.bind_apply, ND.pure_apply]
      constructor
      · rintro ⟨_, ⟨k, hk, rfl⟩, rfl⟩
        exact ⟨k, hk, rfl⟩
      · rintro ⟨k, hk, rfl⟩
        exact ⟨_, ⟨k, hk, rfl⟩, rfl⟩
    | some k =>
      cases k with
      | zero =>
        simp only [ND.map_apply, ND.pure_apply, exists_eq_left]
        exact empty (by simp [sliceCount])
      | succ n =>
        refine Iff.trans ?_ (kept (min (n + 1) (b.card - skip)) (by simp [sliceCount]))
        simp only [window, ND.map_apply, ND.bind_apply, ND.pure_apply]
        constructor
        · rintro ⟨_, ⟨k, hk, _, rfl, rfl⟩, rfl⟩
          exact ⟨k, hk, rfl⟩
        · rintro ⟨k, hk, rfl⟩
          exact ⟨_, ⟨k, hk, _, rfl, rfl⟩, rfl⟩

/-- For all integers {lit}`offset` and {lit}`limit` and all bags {lit}`b` and {lit}`c`: a window of the bag {lit}`b`
without ORDER BY, under SQLite's OFFSET {lit}`offset` and LIMIT {lit}`limit`, can have the rows {lit}`c` if
and only if {lit}`c` is a sub-bag of {lit}`b` with this number of rows: {lit}`card b - max offset 0` for a
negative limit, else the smaller of the limit and that number.
Proof sketch: {name}`window_ofBag_iff` with SQLite's values ({name}`sqliteOffset`,
{name}`sqliteLimit`). -/
theorem window_sqlite_ofBag_iff (offset limit : Int) (b c : Bag α) :
    (toBag <$> (ofBag b).window (sqliteOffset offset) (sqliteLimit limit)) c ↔
      c.Sub b ∧ c.card = (if limit < 0 then b.card - offset.toNat
        else min limit.toNat (b.card - offset.toNat)) := by
  rw [window_ofBag_iff]
  unfold sqliteLimit sqliteOffset
  split <;> rfl

end Ranked

end Belay.Sqlite.Model.Bags
