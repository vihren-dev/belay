module

public import Belay.Sqlite.Model.Bags.Bag
public import Belay.Sqlite.Model.Bags.Choice
public import Belay.Sqlite.Model.Bags.Ranked
public import Belay.Sqlite.Model.Bags.Window
import Belay.Sqlite.Model.Bags.ArrangeLaws
import Belay.Sqlite.Model.Bags.BagLaws
import Belay.Sqlite.Model.Bags.ChoiceLaws
import Belay.Sqlite.Model.Bags.WindowResultsLaws
import all Belay.Sqlite.Model.Bags.Bag
import all Belay.Sqlite.Model.Bags.Choice
import all Belay.Sqlite.Model.Bags.Ranked
import all Belay.Sqlite.Model.Bags.Window

public section

set_option doc.verso true

/-!
# A window commutes with a map of the rows

{name}`Belay.Sqlite.Model.Bags.Ranked.window` chooses rows only in a tie group that it cuts. A map
of the rows, for example the projection of a record to its result row, does not change which
groups the window keeps or cuts, and each sub-bag of a mapped group is the map of a sub-bag of the
group. So the window of the mapped ranking permits exactly the maps of the results of the window
({lit}`Ranked.window_map`). A list evaluator that maps each row after the window lists the same
results as one that maps each row before it.
-/

namespace Belay.Sqlite.Model.Bags

variable {α β : Type}

/-- For each function {lit}`f`, list {lit}`m` and list {lit}`l` such that {lit}`m` is a permutation
of the map of {lit}`l` by {lit}`f`: a permutation {lit}`l'` of {lit}`l` exists whose map by
{lit}`f` is {lit}`m`.
Proof sketch: induction on {lit}`m`. The first row of {lit}`m` is the image of a row of {lit}`l`;
take this row first, and the rest follows from the rest of {lit}`l`. -/
theorem exists_perm_map_eq (f : α → β) :
    ∀ (m : List β) (l : List α), m.Perm (l.map f) → ∃ l' : List α, l'.Perm l ∧ l'.map f = m
  | [], l, p => by
    have empty : l.map f = [] := (List.Perm.nil_eq p).symm
    exact ⟨[], by rw [List.map_eq_nil_iff.mp empty], rfl⟩
  | b :: m, l, p => by
    obtain ⟨a, member, rfl⟩ := List.mem_map.mp (p.subset (List.mem_cons_self ..))
    obtain ⟨s, t, rfl⟩ := List.append_of_mem member
    have moved : (f a :: m).Perm (f a :: (s ++ t).map f) :=
      p.trans (by rw [List.map_append, List.map_cons, List.map_append]; exact List.perm_middle)
    obtain ⟨rest, perm, mapped⟩ := exists_perm_map_eq f m (s ++ t) (List.Perm.cons_inv moved)
    exact ⟨a :: rest, (perm.cons a).trans List.perm_middle.symm, by rw [List.map_cons, mapped]⟩

namespace Ranked

/-- For each function {lit}`f` and lists of groups {lit}`cs'` whose bags are the groups of the
ranking {lit}`r` mapped by {lit}`f`: lists {lit}`cs` exist whose bags are the groups of {lit}`r`
and whose maps by {lit}`f` are {lit}`cs'`. So each arrangement of the mapped groups is the map of
an arrangement of the groups.
Proof sketch: induction on {lit}`r`, with {name}`exists_perm_map_eq` for each group. -/
theorem exists_lists_map (f : α → β) :
    ∀ (r : Ranked α) (cs' : List (List β)), cs'.map Bag.ofList = Ranked.map f r →
      ∃ cs : List (List α), cs.map Bag.ofList = r ∧ cs.map (·.map f) = cs'
  | [], [], _ => ⟨[], rfl, rfl⟩
  | [], _ :: _, e | _ :: _, [], e => by simp [Ranked.map] at e
  | g :: gs, c' :: cs', e => by
    simp only [Ranked.map, List.map_cons, List.cons.injEq] at e
    obtain ⟨c₀, rfl⟩ := Bag.exists_ofList g
    rw [Bag.map_ofList, Bag.ofList_eq_iff] at e
    obtain ⟨c, perm, mapped⟩ := exists_perm_map_eq f c' c₀ e.1
    obtain ⟨cs, groups, rest⟩ := exists_lists_map f gs cs' e.2
    exact ⟨c :: cs, by rw [List.map_cons, groups, Bag.ofList_eq_iff.mpr perm],
      by rw [List.map_cons, mapped, rest]⟩

/-- For each function {lit}`f`, window and list of groups {lit}`cs`: the window of the mapped
groups is the map of the window of the groups. A map keeps the length of each group, so the
window keeps and cuts the same groups.
Proof sketch: induction on {lit}`cs`, by the cases of {name}`windowLists`; a map commutes with a
drop and a take. -/
theorem windowLists_map (f : α → β) :
    ∀ (skip : Nat) (keep : Option Nat) (cs : List (List α)),
      windowLists skip keep (cs.map (·.map f)) = (windowLists skip keep cs).map (·.map f)
  | _, _, [] => rfl
  | skip, keep, c :: cs => by
    simp only [List.map_cons, windowLists, List.length_map]
    split
    · exact windowLists_map f _ keep cs
    · match keep with
      | none => simp [List.map_drop]
      | some 0 => rfl
      | some (n + 1) =>
        simp only [List.map_cons, List.map_drop, List.map_take]
        rw [windowLists_map f 0 _ cs]

/-- For each function {lit}`f`, offset {lit}`skip`, limit {lit}`keep` and ranking {lit}`r`: the
maps by {lit}`f` of the results of the window of {lit}`r` are exactly the results of the window
of the map of {lit}`r` ({name}`Ranked.map`). For example, the window of the records of a query and
then the projection to the result rows permits the same rankings as the window of the projected
tie groups.
Proof sketch: a result of a window is the window of one arrangement of each group
({name}`window_iff`). The map of such a result is the window of the mapped arrangements
({name}`windowLists_map`), and each arrangement of the mapped groups is the map of an arrangement
of the groups ({name}`exists_lists_map`). -/
theorem window_map (f : α → β) (skip : Nat) (keep : Option Nat) (r : Ranked α) :
    Ranked.map f <$> r.window skip keep = (Ranked.map f r).window skip keep := by
  have shown (cs : List (List α)) : Ranked.map f ((windowLists skip keep cs).map Bag.ofList) =
      (windowLists skip keep (cs.map (·.map f))).map Bag.ofList := by
    simp [Ranked.map, windowLists_map, Bag.map_ofList]
  refine ND.ext fun w => ⟨?_, fun permitted => ?_⟩
  · rintro ⟨w₀, permitted, rfl⟩
    obtain ⟨cs, groups, rfl⟩ := (window_iff skip keep r w₀).mp permitted
    refine (window_iff skip keep _ _).mpr ⟨cs.map (·.map f), ?_, shown cs⟩
    simp [← groups, Ranked.map, Bag.map_ofList]
  · obtain ⟨cs', groups', rfl⟩ := (window_iff skip keep _ w).mp permitted
    obtain ⟨cs, groups, rfl⟩ := exists_lists_map f r cs' groups'
    exact ⟨_, (window_iff skip keep r _).mpr ⟨cs, groups, rfl⟩, (shown cs).symm⟩

end Ranked

/-! Laws for SQLite LIMIT/OFFSET parameter normalization. -/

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

/-!
# The list function of each choice step gives a permitted result

Each step of the module that chooses reads an arrangement of its rows. Its list function,
applied to a list of the rows, gives one result that the step permits. An evaluator that
computes on lists therefore gives a permitted result of each step: its sample.
-/

namespace Bag
variable {α β : Type}

/-- For each list function {lit}`f`, bag {lit}`b` and arrangement {lit}`l` of {lit}`b`: the step
{lit}`f <$> b.arrange` permits {lit}`f l`. This is the general form of the lemmas below.
Proof sketch: the arrangement {lit}`l` is the witness of the mapped step, and {lit}`f` applied to
{lit}`l` gives the claimed value by reflexivity. -/
theorem map_arrange_sample (f : List α → β) {b : Bag α} {l : List α} (h : b.arrange l) :
    (f <$> b.arrange) (f l) :=
  ⟨l, h, rfl⟩

/-- For each limit {lit}`n` and list {lit}`l`: LIMIT {lit}`n` on the bag of {lit}`l` permits the bag
of the first {lit}`n` rows of {lit}`l`. -/
theorem take_sample (n : Nat) (l : List α) : (ofList l).take n (ofList (l.take n)) :=
  map_arrange_sample _ rfl

/-- For each list function {lit}`f` and list {lit}`l`: the aggregate {lit}`f` of the bag of {lit}`l`
permits {lit}`f l`. -/
theorem aggregate_sample (f : List α → β) (l : List α) : (ofList l).aggregate f (f l) :=
  map_arrange_sample _ rfl

/-- For each Boolean comparison {lit}`same` and list {lit}`l`: DISTINCT under {lit}`same` on the bag
of {lit}`l` permits the bag of the rows that {name}`firstOfEach` keeps. In list order, it skips a
row when a row that it kept before compares true against it, and it keeps each other row. -/
theorem distinct_sample (same : α → α → Bool) (l : List α) :
    (ofList l).distinct same (ofList (firstOfEach same l)) :=
  map_arrange_sample _ rfl

end Bag

namespace Ranked
variable {α : Type}

/-- For each {lit}`le` and list {lit}`l`: ORDER BY {lit}`le` on the bag of {lit}`l` permits the tie
groups of the merge sort of {lit}`l`, each as a bag. -/
theorem rank_sample (le : α → α → Bool) (l : List α) :
    rank le (Bag.ofList l) ((tieGroups (ties le) (l.mergeSort le)).map Bag.ofList) :=
  Bag.map_arrange_sample _ rfl

/-- For each offset {lit}`skip`, limit {lit}`keep` and list {lit}`gs` of tie groups, each a list:
the window of the groups, each as a bag, permits a ranking that permits the slice of the
concatenation of {lit}`gs`. The rows that OFFSET and LIMIT take from the list of the rows are a
permitted result.
Proof sketch: the groups permit the concatenation ({name}`arrange_map_ofList`), and the lists of
the window are the slices of the lists of the groups ({name}`window_arrange`). -/
theorem window_sample (skip : Nat) (keep : Option Nat) (gs : List (List α)) :
    ∃ w, window skip keep (gs.map Bag.ofList) w ∧ arrange w (slice skip keep gs.flatten) := by
  have h : (slice skip keep <$> arrange (gs.map Bag.ofList)) (slice skip keep gs.flatten) :=
    ⟨_, arrange_map_ofList gs, rfl⟩
  rw [← window_arrange] at h
  exact h

end Ranked

end Belay.Sqlite.Model.Bags
