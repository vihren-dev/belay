import Belay.Sqlite.Model.Bags.Choice

set_option doc.verso true

/-!
# The results of LIMIT on a list

{name}`Belay.Sqlite.Model.Bags.Bag.take` gives the meaning of LIMIT on a bag. A model that reads
its rows as a list lists the same results with {lit}`subBagsOf`: the bags of the sublists of the
right length, each bag once.
-/

namespace Belay.Sqlite.Model.Bags

namespace Bag
variable {α : Type}

/-- The sublists of {lit}`l` with {lit}`k` rows, each with its rows in the order of {lit}`l`. For
example, the sublists of {lit}`[a, b, c]` with two rows are {lit}`[a, b]`, {lit}`[a, c]` and
{lit}`[b, c]`. When {lit}`k` is more than the length of {lit}`l`, the result is empty. At each
row, the guard skips the branch without the row when the rest of the list has fewer than
{lit}`k` rows, so it skips each branch that leaves out a row that a sublist needs. Thus, when
{lit}`k` is at most the length of {lit}`l`, each branch ends in a sublist with {lit}`k` rows, and
the kernel takes a number of steps that grows with the number of these sublists and the length of
{lit}`l`, not with the number of all subsets of {lit}`l`. For example, {lit}`l` has one sublist
with all its rows, and the guard skips each branch that leaves out a row. -/
def sublistsOfLength : Nat → List α → List (List α)
  | 0, _ => [[]]
  | _ + 1, [] => []
  | k + 1, x :: xs =>
    (sublistsOfLength k xs).map (x :: ·) ++ if xs.length ≤ k then [] else sublistsOfLength (k + 1) xs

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

/-- The results of LIMIT {lit}`n` on the bag of the rows of {lit}`l`, each once: the bags of the
sublists of {lit}`l` with {lit}`min n l.length` rows. For example, LIMIT 1 on the rows
{lit}`[a, a, b]` gives the bags of {lit}`[a]` and {lit}`[b]`. The order of the results follows
the order of {lit}`l`. The decision of equality of bags removes the repeated results. -/
def subBagsOf [DecidableEq (Bag α)] (n : Nat) (l : List α) : List (Bag α) :=
  ((sublistsOfLength (min n l.length) l).map ofList).eraseDups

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

end Bag

end Belay.Sqlite.Model.Bags
