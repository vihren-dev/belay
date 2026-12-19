module

public import Belay.Sqlite.Model.Bags.Bag
import all Belay.Sqlite.Model.Bags.Bag

public section

set_option doc.verso true

/-!
# Arrangements of a bag

SQLite produces the rows of a bag in some order that it does not promise. {lit}`Bag.arrange b`
is the set of these orders. It is the one source of nondeterminism in this model: LIMIT
without ORDER BY, DISTINCT under a collation and order-sensitive aggregates are list
functions applied to an arrangement.
-/

namespace Belay.Sqlite.Model.Bags

namespace Bag
variable {α β : Type}

/-- The lists in which SQLite may produce the bag: the one source of nondeterminism. For
example, the bag of {lit}`[1, 2]` permits {lit}`[1, 2]` and {lit}`[2, 1]`. -/
def arrange (b : Bag α) : ND (List α) := fun l => ofList l = b

/-- For each bag {lit}`b` and list {lit}`l`: {lit}`l` is an arrangement of {lit}`b` if and only if the bag of {lit}`l`
is {lit}`b`.
Proof sketch: by the definition of {name}`Bag.arrange`. -/
@[simp] theorem arrange_apply (b : Bag α) (l : List α) : b.arrange l ↔ ofList l = b := by rfl

/-- For all lists {lit}`l` and {lit}`m`: {lit}`m` is an arrangement of the bag of {lit}`l` if and only if {lit}`m` is
a permutation of {lit}`l`.
Proof sketch: {name}`ofList_eq_iff`. -/
theorem arrange_ofList_iff {l m : List α} : (ofList l).arrange m ↔ m.Perm l :=
  ofList_eq_iff

end Bag

/-!
# Ranked rows

ORDER BY ranks a bag into tie groups. The groups are in order, and the rows of one group are
a bag: SQLite may produce them in any order. A query without ORDER BY has one group.
-/

/-- Rows in the order of ORDER BY: tie groups in order, each a bag. For example,
{lit}`[{1}, {2, 3}]` gives 1 first, then 2 and 3 in either order. -/
abbrev Ranked (α : Type) := List (Bag α)

namespace Ranked
variable {α β : Type}

/-- A bag as one tie group: a query without ORDER BY. -/
def ofBag (b : Bag α) : Ranked α := [b]

/-- The rows without their order: a subquery read as a source. -/
def toBag (r : Ranked α) : Bag α := r.foldr (· ++ ·) (Bag.ofList [])

/-- The rows mapped one by one: a projection after ORDER BY keeps the tie groups. -/
def map (f : α → β) (r : Ranked α) : Ranked β := List.map (Bag.map f) r

/-- The lists in which SQLite may produce the rows: each group in some order, the groups in
their order. -/
def arrange : Ranked α → ND (List α)
  | [] => pure []
  | g :: gs => do
    let l ← g.arrange
    let m ← arrange gs
    pure (l ++ m)

/-- For each list {lit}`l`: the ranking without groups permits {lit}`l` if and only if {lit}`l` is empty.
Proof sketch: by the definition of {name}`Ranked.arrange`. -/
@[simp] theorem arrange_nil_apply (l : List α) : arrange ([] : Ranked α) l ↔ l = [] := by rfl

/-- For each group {lit}`g`, groups {lit}`gs` and list {lit}`l`: {lit}`g :: gs` permits {lit}`l` if and only if {lit}`l` is
an arrangement of {lit}`g` followed by a list that {lit}`gs` permits.
Proof sketch: by the definition of {name}`Ranked.arrange`. -/
@[simp] theorem arrange_cons_apply (g : Bag α) (gs : Ranked α) (l : List α) :
    arrange (g :: gs) l ↔ ∃ l₁, g.arrange l₁ ∧ ∃ l₂, arrange gs l₂ ∧ l = l₁ ++ l₂ := by rfl

/-!
# Tie groups of a sorted list

ORDER BY sorts the rows and then splits them into runs of rows that tie. For a total preorder,
the tie groups of a sorted list, as bags, depend only on the bag of the
list: two sorted permutations of each other have the same tie groups up to the order inside
each group.
-/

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

variable (le : α → α → Bool)

/-!
# ORDER BY

{lit}`rank le b` sorts an arrangement of {lit}`b` with a stable merge sort and splits the result into
tie groups. For a total preorder the result does not depend on the arrangement
({lit}`rank_deterministic`). Without ORDER BY every pair of rows ties, and the rows form one
group ({lit}`observe_rank_trivial`).
-/

/-- ORDER BY with a total preorder {lit}`le`: a stable sort of an arrangement, split into tie
groups. For example, ORDER BY the first component on the bag of {lit}`[(2, a), (1, b), (2, c)]`
gives {lit}`[{(1, b)}, {(2, a), (2, c)}]`. Without ORDER BY, use {lit}`fun _ _ => true`: every
pair of rows ties and the bag is one group. -/
def rank (b : Bag α) : ND (Ranked α) :=
  (fun l => (tieGroups (ties le) (l.mergeSort le)).map Bag.ofList) <$> b.arrange

/-!
# The tie groups of a list

{name}`Belay.Sqlite.Model.Bags.Ranked.rank` gives the meaning of ORDER BY on a bag. A model
that reads its rows as a list computes the same ranking with {lit}`rankLists`: the insertion
sort of the list, split into tie groups. The insertion sort uses only structural recursion, so the kernel can evaluate it.
-/

/-- The tie groups of the rows of {lit}`l` by {lit}`le`, each as a list: the insertion sort of
{lit}`l`, split into runs of rows that tie. For example, by the order of the first component,
the rows {lit}`[(2, a), (1, b), (2, c)]` give the groups {lit}`[[(1, b)], [(2, a), (2, c)]]`.
Without ORDER BY, use {lit}`fun _ _ => true`: every pair of rows ties, and the rows of a list
with rows are one group. -/
def rankLists (l : List α) : List (List α) := tieGroups (ties le) (stableSort le l)

/-!
# The decision whether ranked rows permit a list

{name}`Belay.Sqlite.Model.Bags.Ranked.arrange` gives the lists in which SQLite may produce ranked
rows. {lit}`permits` decides, for one list, whether it is one of them: the list starts with an
arrangement of the first group, and the rest is a list of the other groups.
-/

variable [DecidableEq α]

/-- Whether the ranked rows {lit}`r` permit the list {lit}`l`: for each group in order, the next
rows of {lit}`l`, as many as the group has, are the bag of the group, and no row is left. For
example, {lit}`[{1, 2}, {3}]` permits {lit}`[2, 1, 3]` and not {lit}`[1, 3, 2]`. -/
def permits : Ranked α → List α → Bool
  | [], l => l.isEmpty
  | g :: gs, l => decide (Bag.ofList (l.take g.card) = g) && permits gs (l.drop g.card)

/-- For each type of rows with decidable equality, all ranked rows {lit}`r` and lists {lit}`l`:
{name}`permits` of {lit}`r` and {lit}`l` is true if and only if {lit}`r` permits {lit}`l` ({name}`arrange`).
Proof sketch: induction on {lit}`r`. A list that the groups permit starts with an arrangement of
the first group, which has as many rows as the group, so it is the first rows of the list. -/
theorem permits_iff (r : Ranked α) (l : List α) : permits r l = true ↔ r.arrange l := by
  induction r generalizing l with
  | nil => simp [permits, List.isEmpty_iff]
  | cons g gs ih =>
    simp only [permits, Bool.and_eq_true, decide_eq_true_eq, ih, arrange_cons_apply, Bag.arrange_apply]
    constructor
    · rintro ⟨first, rest⟩
      exact ⟨_, first, _, rest, (List.take_append_drop _ l).symm⟩
    · rintro ⟨l₁, rfl, l₂, rest, rfl⟩
      have len : (Bag.ofList l₁).card = l₁.length := by rfl
      simp only [len, List.take_left', List.drop_left', rest, and_true]

/-- Whether ranked rows permit a list is decidable when equality of rows is: by
{name}`permits`. -/
instance (r : Ranked α) (l : List α) : Decidable (r.arrange l) :=
  decidable_of_iff _ (permits_iff r l)

end Ranked

/-!
# A property of every arrangement

A claim about the rows in the order that SQLite gives them holds for each list that a bag or
ranked rows permit. {lit}`∀ l, b.arrange l → P l` and the same claim for ranked rows are
decidable when {lit}`P` is: the decision checks each permutation of a list of each group
({lit}`permutationsOf`). The number of permutations grows with the factorial of the size of a
group, so {lit}`decide` suits these claims only for small groups.
-/

variable {α : Type}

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

/-- For each item {lit}`a` and lists {lit}`l` and {lit}`m`: {lit}`m` is one of the lists of
{name}`insertEverywhere` exactly when some split {lit}`l₁ ++ l₂` of {lit}`l` gives
{lit}`m = l₁ ++ a :: l₂`. Proof sketch: induction on {lit}`l`; the first list puts {lit}`a` before
the head, and the others keep the head first. -/
theorem mem_insertEverywhere {a : α} {m : List α} : ∀ {l : List α},
    m ∈ insertEverywhere a l ↔ ∃ l₁ l₂, l = l₁ ++ l₂ ∧ m = l₁ ++ a :: l₂
  | [] => by
    simp only [insertEverywhere, List.mem_singleton, List.nil_eq_append_iff]
    exact ⟨fun h => ⟨[], [], ⟨rfl, rfl⟩, h⟩, fun ⟨_, _, ⟨h₁, h₂⟩, h⟩ => by simp [h, h₁, h₂]⟩
  | b :: l => by
    simp only [insertEverywhere, List.mem_cons, List.mem_map, mem_insertEverywhere]
    constructor
    · rintro (rfl | ⟨_, ⟨l₁, l₂, rfl, rfl⟩, rfl⟩)
      · exact ⟨[], b :: l, rfl, rfl⟩
      · exact ⟨b :: l₁, l₂, rfl, rfl⟩
    · rintro ⟨_ | ⟨c, l₁⟩, l₂, split, rfl⟩
      · simp at split; simp [split]
      · simp only [List.cons_append, List.cons.injEq] at split
        obtain ⟨rfl, rfl⟩ := split
        exact .inr ⟨_, ⟨l₁, l₂, rfl, rfl⟩, rfl⟩

/-- For all lists {lit}`m` and {lit}`t`: {lit}`m` is one of the lists of {name}`permutationsOf`
{lit}`t` exactly when {lit}`m` is a permutation of {lit}`t`. Proof sketch: induction on {lit}`t`;
a list with the head inserted into a permutation of the tail is a permutation
({name}`List.perm_middle`), and a permutation of {lit}`a :: l` splits at a copy of {lit}`a` into
such a list ({name}`List.append_of_mem`, {name}`List.Perm.cons_inv`). -/
theorem mem_permutationsOf {m : List α} : ∀ {t : List α}, m ∈ permutationsOf t ↔ m.Perm t
  | [] => by simp [permutationsOf]
  | a :: l => by
    simp only [permutationsOf, List.mem_flatMap, mem_insertEverywhere, mem_permutationsOf]
    constructor
    · rintro ⟨k, perm, l₁, l₂, rfl, rfl⟩
      exact List.perm_middle.trans (perm.cons a)
    · intro perm
      obtain ⟨l₁, l₂, rfl⟩ := List.append_of_mem (perm.symm.subset List.mem_cons_self)
      exact ⟨l₁ ++ l₂, (List.perm_middle.symm.trans perm).cons_inv, l₁, l₂, rfl, rfl⟩

/-- For each list {lit}`t` and property {lit}`P`: {lit}`P` holds for each arrangement of the bag of
{lit}`t` exactly when it holds for each list of {name}`permutationsOf` {lit}`t`. Proof sketch: an
arrangement of the bag of {lit}`t` is a permutation of {lit}`t` ({name}`Bag.arrange_ofList_iff`,
{name}`mem_permutationsOf`). -/
theorem Bag.forall_arrange_ofList_iff (t : List α) (P : List α → Prop) :
    (∀ l, (Bag.ofList t).arrange l → P l) ↔ ∀ l ∈ permutationsOf t, P l := by
  simp only [Bag.arrange_ofList_iff, mem_permutationsOf]

/-- A property holds for each arrangement of a bag: decidable when the property is. The decision
checks each permutation of a list of the bag ({name}`Bag.forall_arrange_ofList_iff`), so its cost
grows with the factorial of the size of the bag. -/
instance Bag.decidableForallArrange (b : Bag α) (P : List α → Prop) [DecidablePred P] :
    Decidable (∀ l, b.arrange l → P l) :=
  Quotient.recOnSubsingleton (motive := fun b => Decidable (∀ l, Bag.arrange b l → P l)) b fun t =>
    decidable_of_iff _ (Bag.forall_arrange_ofList_iff t P).symm

/-- For each group {lit}`g`, groups {lit}`gs` and property {lit}`P`: {lit}`P` holds for each list
that {lit}`g :: gs` permits exactly when it holds for {lit}`l₁ ++ l₂` for each arrangement
{lit}`l₁` of {lit}`g` and each list {lit}`l₂` that {lit}`gs` permits. Proof sketch: by
{name}`Ranked.arrange_cons_apply`. -/
theorem Ranked.forall_arrange_cons_iff (g : Bag α) (gs : Ranked α) (P : List α → Prop) :
    (∀ l, Ranked.arrange (g :: gs) l → P l) ↔
      ∀ l₁, g.arrange l₁ → ∀ l₂, Ranked.arrange gs l₂ → P (l₁ ++ l₂) := by
  simp only [Ranked.arrange_cons_apply]
  exact ⟨fun h l₁ h₁ l₂ h₂ => h _ ⟨l₁, h₁, l₂, h₂, rfl⟩, fun h _ ⟨l₁, h₁, l₂, h₂, e⟩ => e ▸ h l₁ h₁ l₂ h₂⟩

/-- A property holds for each list that ranked rows permit: decidable when the property is. The
decision takes the groups one by one ({name}`Ranked.forall_arrange_cons_iff`) and checks each
arrangement of each group ({name}`Bag.decidableForallArrange`). -/
instance Ranked.decidableForallArrange : (r : Ranked α) → (P : List α → Prop) → [DecidablePred P] →
    Decidable (∀ l, Ranked.arrange r l → P l)
  | [], P, _ => decidable_of_iff (P []) (by simp)
  | g :: gs, P, _ =>
    have : DecidablePred fun l₁ => ∀ l₂, Ranked.arrange gs l₂ → P (l₁ ++ l₂) := fun l₁ =>
      Ranked.decidableForallArrange gs fun l₂ => P (l₁ ++ l₂)
    decidable_of_iff _ (Ranked.forall_arrange_cons_iff g gs P).symm

/-!
# Groups arranged by a list of arrangements

A certificate can hold arrangements of some groups as a list without positions: each entry
replaces the group of which it is a permutation ({lit}`Ranked.arrangeGroups`). When the groups are
apart (no two groups share a row) and not empty, the entries name their groups exactly: the list
of one arrangement for each group, in order, gives back these arrangements
({lit}`arrangeGroups_self`), and entries that are no permutation of a group change nothing
({lit}`arrangeGroups_filter`).
-/

namespace Ranked
variable {α : Type} [BEq α]

/-- Each group of {lit}`groups` replaced by the first entry of {lit}`arrangements` that is a
permutation of it ({name}`List.isPerm`), or kept when no entry is. For example, the entries
{lit}`[[2, 1]]` arrange the groups {lit}`[[1, 2], [3]]` as {lit}`[[2, 1], [3]]`. Without entries,
use {lit}`[]`: the groups stay as they are. -/
def arrangeGroups (arrangements groups : List (List α)) : List (List α) :=
  groups.map fun group => (arrangements.find? (·.isPerm group)).getD group

end Ranked

end Belay.Sqlite.Model.Bags
