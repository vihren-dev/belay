module

@[expose] public section

set_option doc.verso true

/-! The evaluator, bag model and certificates share list operations
that the kernel can evaluate. They compare classes and enumerate
permutations and fixed-length sublists. The list operation {lit}`rankLists`
computes the stable ORDER BY groups used by the bag model. -/

namespace Belay.Sqlite.Model
namespace Bags
variable {α : Type}

/-- Insert {lit}`item` after each leading row {lit}`head` with {lit}`le head item`. In a sorted list, the item
goes after its equals. -/
def insertStable (le : α → α → Bool) (item : α) : List α → List α
  | [] => [item]
  | head :: tail => if le head item then head :: insertStable le item tail else item :: head :: tail

/-- The insertion sort by {lit}`le`: each row, in list order, goes after its equals. Unlike
{name}`List.mergeSort`, it uses only structural recursion, so the kernel can evaluate it. -/
def stableSort (le : α → α → Bool) (items : List α) : List α :=
  items.foldl (fun sorted item => insertStable le item sorted) []

/-- For each {lit}`le`, row {lit}`item` and list {lit}`items`: the insertion of {lit}`item` into {lit}`items` is a
permutation of {lit}`item :: items`.
Proof sketch: induction on {lit}`items`; when the item goes after the head, one swap moves it to the
front. -/
theorem insertStable_perm (le : α → α → Bool) (item : α) :
    ∀ items : List α, (insertStable le item items).Perm (item :: items)
  | [] => .refl _
  | head :: tail => by
    unfold insertStable
    split
    · exact ((insertStable_perm le item tail).cons head).trans (.swap item head tail)
    · exact .refl _

/-- For each {lit}`le` and all lists {lit}`items` and {lit}`start`: the insertion of the rows of {lit}`items`, one
by one, into {lit}`start` gives a permutation of {lit}`start ++ items`.
Proof sketch: induction on {lit}`items`, for each {lit}`start`; each insertion is a permutation of the row
in front of {lit}`start`, and moving the row to the middle is a permutation too. -/
theorem foldl_insertStable_perm (le : α → α → Bool) : ∀ (items start : List α),
    (items.foldl (fun sorted item => insertStable le item sorted) start).Perm (start ++ items)
  | [], start => by simp
  | item :: items, start => by
    simp only [List.foldl_cons]
    refine (foldl_insertStable_perm le items _).trans ?_
    exact ((insertStable_perm le item start).append_right items).trans List.perm_middle.symm

/-- For each {lit}`le` and list {lit}`items`: the sort of {lit}`items` is a permutation of {lit}`items`.
Proof sketch: the sort inserts the rows into the empty list, so the previous law applies. -/
theorem stableSort_perm (le : α → α → Bool) (items : List α) :
    (stableSort le items).Perm items := by
  simpa [stableSort] using foldl_insertStable_perm le items []

/-- For each transitive and total {lit}`le`, row {lit}`item` and list {lit}`items` sorted by {lit}`le`: the
insertion of {lit}`item` into {lit}`items` is sorted by {lit}`le`.
Proof sketch: induction on {lit}`items`. When the item goes after the head, the head is at most the
item and each later row. When it goes before the head, totality puts the item at most the
head, and transitivity at most each later row. -/
theorem insertStable_sorted (le : α → α → Bool) (trans : ∀ a b c, le a b → le b c → le a c)
    (total : ∀ a b, le a b || le b a) (item : α) :
    ∀ items : List α, items.Pairwise (le · ·) → (insertStable le item items).Pairwise (le · ·)
  | [], _ => by simp [insertStable]
  | head :: tail, sorted => by
    rw [List.pairwise_cons] at sorted
    unfold insertStable
    split
    · rename_i before
      refine List.pairwise_cons.2
        ⟨fun x member => ?_, insertStable_sorted le trans total item tail sorted.2⟩
      rcases List.mem_cons.1 ((insertStable_perm le item tail).mem_iff.1 member) with equal | later
      · exact equal ▸ before
      · exact sorted.1 x later
    · rename_i after
      have first : le item head := by simpa [after] using total head item
      refine List.pairwise_cons.2 ⟨fun x member => ?_, List.pairwise_cons.2 sorted⟩
      rcases List.mem_cons.1 member with equal | later
      · exact equal ▸ first
      · exact trans _ _ _ first (sorted.1 x later)

/-- For each transitive and total {lit}`le` and list {lit}`items`: the sort of {lit}`items` is sorted by
{lit}`le`.
Proof sketch: the empty list is sorted, and each insertion keeps the order. -/
theorem stableSort_sorted (le : α → α → Bool) (trans : ∀ a b c, le a b → le b c → le a c)
    (total : ∀ a b, le a b || le b a) (items : List α) :
    (stableSort le items).Pairwise (le · ·) := by
  suffices ∀ (items start : List α), start.Pairwise (le · ·) →
      (items.foldl (fun sorted item => insertStable le item sorted) start).Pairwise (le · ·) from
    this items [] .nil
  intro items
  induction items with
  | nil => exact fun _ sorted => sorted
  | cons item items ih =>
    exact fun start sorted => ih _ (insertStable_sorted le trans total item start sorted)

namespace Ranked

/-- The longest runs of adjacent rows that tie. For example, when equal numbers tie,
{lit}`[1, 1, 2, 1]` gives {lit}`[[1, 1], [2], [1]]`. -/
def tieGroups (tie : α → α → Bool) : List α → List (List α)
  | [] => []
  | x :: xs => match tieGroups tie xs with
    | (y :: g) :: gs => if tie x y then (x :: y :: g) :: gs else [x] :: (y :: g) :: gs
    | [] :: gs => [x] :: gs
    | [] => [[x]]

/-- Two rows tie under {lit}`le` when each is at most the other. -/
def ties (le : α → α → Bool) (x y : α) : Bool := le x y && le y x

/-- The tie groups of the rows of {lit}`l` by {lit}`le`, each as a list: the insertion sort of
{lit}`l`, split into runs of rows that tie. For example, by the order of the first component,
the rows {lit}`[(2, a), (1, b), (2, c)]` give the groups {lit}`[[(1, b)], [(2, a), (2, c)]]`.
Without ORDER BY, use {lit}`fun _ _ => true`: every pair of rows ties, and the rows of a list
with rows are one group. -/
def rankLists (le : α → α → Bool) (l : List α) : List (List α) := tieGroups (ties le) (stableSort le l)

end Ranked

/-- The lists that put {lit}`a` at one position of {lit}`l`, from the first position to the last.
For example, {assert}`insertEverywhere 0 [1, 2] = [[0, 1, 2], [1, 0, 2], [1, 2, 0]]`. -/
def insertEverywhere (a : α) : List α → List (List α)
  | [] => [[a]]
  | b :: l => (a :: b :: l) :: (insertEverywhere a l).map (b :: ·)

/-- The permutations of a list: each permutation of the tail with the head at each position. For
example, {assert}`permutationsOf [1, 2] = [[1, 2], [2, 1]]`. -/
def permutationsOf : List α → List (List α)
  | [] => [[]]
  | a :: l => (permutationsOf l).flatMap (insertEverywhere a)

namespace Bag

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

end Bag
end Bags

namespace Certificates
variable {α : Type} [BEq α]

/-- Whether all members of a list are equal: then each arrangement of the list is the list. -/
def allEqual : List α → Bool
  | [] => true
  | a :: rest => rest.all (· == a)


/-- Whether each class of the rows of {lit}`l` under {lit}`same` has one distinct row: for all
rows {lit}`a` and {lit}`b` of {lit}`l`, {lit}`same a b` is {lit}`a == b`. The test compares whole
rows. -/
def classesSingle (same : α → α → Bool) (l : List α) : Bool :=
  l.all fun a => l.all fun b => same a b == (a == b)

end Certificates
end Belay.Sqlite.Model
