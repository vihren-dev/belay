module

public section

set_option doc.verso true

/-!
# Bags of rows

SQLite does not promise an order for the rows of a query without ORDER BY. Such rows form a
bag: a list up to permutation. This module defines bags, nondeterministic results, and the
operations relational algebra applies to them.
-/

namespace Belay.Sqlite.Model.Bags

/-- Rows whose order SQLite does not promise: lists up to permutation. For example, the bags of
{lit}`[1, 2]` and {lit}`[2, 1]` are equal, and the bags of {lit}`[1, 1]` and {lit}`[1]` are not. -/
@[expose] def Bag (α : Type) : Type := Quotient (List.isSetoid α)

/-!
# Nondeterministic results

A query denotes the set of results that SQLite may give. {lit}`ND α` is that set, given as a
predicate on {lit}`α`. The monad structure composes the steps of a query plan: a later step may
depend on the result that an earlier step gave.
-/

/-- The results that a computation may give. SQLite may return any of them. -/
@[expose] def ND (α : Type) : Type := α → Prop

/-- The monad of result sets. {lit}`pure a` permits only {lit}`a`. {lit}`m >>= f` permits each result of
{lit}`f a`, for each result {lit}`a` that {lit}`m` permits. -/
instance : Monad ND where
  pure a := fun b => b = a
  bind m f := fun b => ∃ a, m a ∧ f a b

/-!
# Certain results and inclusion of result sets

A computation is certain when it permits exactly one result. One result set is included in
another when the second permits each result of the first. {lit}`bind` keeps inclusion, so a step
that permits fewer results gives a composition that permits fewer results. The sample lemmas
build one permitted result of a composition from one result of each step.
-/

namespace ND
variable {α β : Type}

/-- {lit}`m` is certain: it is {lit}`pure a` for a result {lit}`a`, so it permits exactly one
result. For example, {lit}`pure 1` is certain. -/
@[expose] def Certain (m : ND α) : Prop := ∃ a, m = pure a

/-- Inclusion of result sets: {lit}`m₁ ≤ m₂` when {lit}`m₂` permits each result that {lit}`m₁`
permits. -/
instance : LE (ND α) := ⟨fun m₁ m₂ => ∀ a, m₁ a → m₂ a⟩

end ND

namespace Bag
variable {α β γ : Type}

-- Kernel decisions compare quotient representatives and must reduce the list constructor.
/-- The bag of the rows of a list. The bag keeps the duplicates of the list and loses its order. -/
@[expose] def ofList (l : List α) : Bag α := Quotient.mk _ l

/-- For all lists {lit}`l` and {lit}`m`: the bags of {lit}`l` and {lit}`m` are equal if and only if {lit}`m` is a
permutation of {lit}`l`.
Proof sketch: a bag is a class of the quotient by permutation, so two lists give one class exactly
when they are permutations of each other ({name}`Quotient.exact`, {name}`Quotient.sound`). -/
theorem ofList_eq_iff {l m : List α} : ofList l = ofList m ↔ l.Perm m :=
  ⟨Quotient.exact, fun p => Quotient.sound p⟩

/-- To prove a property of every bag, it is sufficient to prove it for the bag of every
list.
Proof sketch: induction on the quotient ({name}`Quotient.inductionOn`): each bag is the bag of a
list. -/
@[elab_as_elim] theorem induction_on {motive : Bag α → Prop} (b : Bag α)
    (of_list : ∀ l, motive (ofList l)) : motive b :=
  Quotient.inductionOn b of_list

/-- The number of rows, with their duplicates. For example, the bag of {lit}`[1, 1, 2]` has three
rows. -/
def card : Bag α → Nat := Quotient.lift List.length fun _ _ p => p.length_eq

/-- The rows mapped one by one: a projection. For example, {lit}`(· * 2)` maps the bag of
{lit}`[1, 2]` to the bag of {lit}`[2, 4]`. -/
def map (f : α → β) : Bag α → Bag β :=
  Quotient.lift (fun l => ofList (l.map f)) fun _ _ p => Quotient.sound (p.map f)

/-- The rows that satisfy a condition: WHERE. For example, the odd rows of the bag of
{lit}`[1, 2, 3]` are the bag of {lit}`[1, 3]`. -/
def filter (p : α → Bool) : Bag α → Bag α :=
  Quotient.lift (fun l => ofList (l.filter p)) fun _ _ s => Quotient.sound (s.filter p)

/-- For all lists {lit}`l`, {lit}`m`, {lit}`m'` with {lit}`m` a permutation of {lit}`m'`: the pairs of {lit}`l` with {lit}`m`
are a permutation of the pairs of {lit}`l` with {lit}`m'`.
Proof sketch: induction on {lit}`l`. The pairs of each row of {lit}`l` with {lit}`m` are a
permutation of its pairs with {lit}`m'`, and the permutations of the parts join. -/
private theorem perm_pairs {m m' : List β} (q : m.Perm m') (l : List α) :
    (l.flatMap fun x => m.map (x, ·)).Perm (l.flatMap fun x => m'.map (x, ·)) := by
  induction l with
  | nil => exact .refl _
  | cons x l ih => simpa [List.flatMap_cons] using (q.map _).append ih

/-- Every pair of rows: a join before its condition. For example, the bags of {lit}`[a, b]` and
{lit}`[c]` give the bag of {lit}`[(a, c), (b, c)]`. -/
def product : Bag α → Bag β → Bag (α × β) :=
  Quotient.lift₂ (fun l m => ofList (l.flatMap fun x => m.map (x, ·)))
    fun _ _ _ _ p q => Quotient.sound ((p.flatMap_right _).trans (perm_pairs q _))

/-- A row is a member of a bag when it is a member of a list of the bag. -/
instance : Membership α (Bag α) :=
  ⟨fun b a => Quotient.lift (fun l => a ∈ l) (fun _ _ (p : List.Perm _ _) => propext p.mem_iff) b⟩

/-- Equality of bags is decidable when equality of rows is decidable. The instance compares
two lists of the bags with {name}`List.isPerm`. -/
instance [DecidableEq α] : DecidableEq (Bag α) := fun b c =>
  Quotient.recOnSubsingleton₂ b c fun l m =>
    decidable_of_iff (l.isPerm m) (List.isPerm_iff.trans ofList_eq_iff.symm)

/-- Whether each row of a bag has a property is decidable when the property is: the check reads
a list of the bag. -/
instance (b : Bag α) (p : α → Prop) [DecidablePred p] : Decidable (∀ a ∈ b, p a) :=
  Quotient.recOnSubsingleton b fun l => inferInstanceAs (Decidable (∀ a ∈ l, p a))

/-! Bag append ({lit}`UNION ALL`) and its commutativity and associativity prerequisites used by
quotient lifts in executable bag definitions. -/

/-- The rows of both bags, with their duplicates: UNION ALL. -/
def append : Bag α → Bag α → Bag α :=
  Quotient.lift₂ (fun l m => ofList (l ++ m)) fun _ _ _ _ p q => Quotient.sound (p.append q)

/-- {lit}`b ++ c` is UNION ALL of the bags {lit}`b` and {lit}`c`. -/
instance : Append (Bag α) := ⟨append⟩

/-- For all bags {lit}`b` and {lit}`c`: UNION ALL is commutative, {lit}`b ++ c = c ++ b`.
Proof sketch: on the bags of two lists: {lit}`l ++ m` is a permutation of {lit}`m ++ l`. -/
theorem append_comm (b c : Bag α) : b ++ c = c ++ b := by
  induction b using induction_on with
  | of_list l => induction c using induction_on with
    | of_list m => exact ofList_eq_iff.mpr List.perm_append_comm

/-- For all bags {lit}`b`, {lit}`c` and {lit}`d`: UNION ALL is associative.
Proof sketch: on the bags of three lists, the law of lists {name}`List.append_assoc`. -/
theorem append_assoc (b c d : Bag α) : b ++ c ++ d = b ++ (c ++ d) := by
  induction b using induction_on with
  | of_list l => induction c using induction_on with
    | of_list m => induction d using induction_on with
      | of_list n => exact congrArg ofList (List.append_assoc l m n)

/-!
# A map that can drop rows

{lit}`Bag.filterMap f` maps each row with {lit}`f` and drops each row for which {lit}`f` gives
{lit}`none`. For example, HAVING gives an optional record for each group, and the result keeps the
records that are present. A map ({name}`Belay.Sqlite.Model.Bags.Bag.map`) and a filter
({name}`Belay.Sqlite.Model.Bags.Bag.filter`) are special cases ({lit}`filterMap_some`,
{lit}`filterMap_guard`).
-/

/-- The rows that {lit}`f` maps to a value, each replaced by its value. A row for which {lit}`f`
gives {lit}`none` is dropped. For example, {lit}`fun n => if n = 0 then none else some (n + 1)`
maps the bag of {lit}`[0, 1, 2]` to the bag of {lit}`[2, 3]`. For a plain map, use
{name}`map`. -/
def filterMap (f : α → Option β) : Bag α → Bag β :=
  Quotient.lift (fun l => ofList (l.filterMap f)) fun _ _ p => Quotient.sound (p.filterMap f)

/-!
# Bags of bags and one choice for each row

{lit}`Bag.flatMap` joins the bags that a function gives for the rows of a bag, as a join does.
{lit}`Bag.traverse` makes one independent choice for each row of a bag, for example one row of
each group. A list function gives the same choices in list order ({name}`List.mapM`), and
{lit}`traverse_ofList` connects the two.
-/

/-- For each function {lit}`f` and all lists {lit}`l` and {lit}`m`: if {lit}`m` is a permutation of
{lit}`l`, then the unions of the bags that {lit}`f` gives for the rows of {lit}`l` and of {lit}`m`
are equal.
Proof sketch: induction on the permutation; a swap of two rows swaps two parts of a union, and
UNION ALL is associative and commutative. -/
private theorem union_perm (f : α → Bag β) {l m : List α} (p : l.Perm m) :
    (l.map f).foldr (· ++ ·) (ofList []) = (m.map f).foldr (· ++ ·) (ofList []) := by
  induction p with
  | nil => rfl
  | cons x _ ih => simp only [List.map_cons, List.foldr_cons, ih]
  | swap x y l =>
    simp only [List.map_cons, List.foldr_cons]
    rw [← append_assoc, append_comm (f y), append_assoc]
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- The union of the bags that {lit}`f` gives for the rows of a bag: a join that pairs each row
with the rows of another source. For example, {lit}`fun a => ofList [a, a]` maps the bag of
{lit}`[1, 2]` to the bag of {lit}`[1, 1, 2, 2]`. -/
def flatMap (f : α → Bag β) : Bag α → Bag β :=
  Quotient.lift (fun l => (l.map f).foldr (· ++ ·) (ofList [])) fun _ _ p => union_perm f p

/-- One independent choice for each row: {lit}`traverse f b` permits each bag of the results that
{lit}`f` permits for the rows of {lit}`b`, one result for each row. It is a bag of pairs (row,
result) whose rows are the rows of {lit}`b`, each pair permitted by {lit}`f`, and whose results are
the permitted bag. For example, with {lit}`f a` permitting {lit}`a` and {lit}`a + 10`, the bag of
{lit}`[1, 2]` permits the bags of {lit}`[1, 2]`, {lit}`[11, 2]`, {lit}`[1, 12]` and {lit}`[11, 12]`.
-/
def traverse (f : α → ND β) (b : Bag α) : ND (Bag β) := fun out =>
  ∃ pairs : Bag (α × β), pairs.map Prod.fst = b ∧ pairs.map Prod.snd = out ∧
    ∀ p ∈ pairs, f p.1 p.2

end Bag

/-!
# OFFSET and LIMIT on lists

{lit}`slice skip keep l` is the part of a list that OFFSET {lit}`skip` and LIMIT {lit}`keep` take. The
characterization of sub-bags shows that lists of a sub-bag of size {lit}`j` are exactly the middle
slices of length {lit}`j` of the arrangements of the bag ({lit}`take_bind_arrange`).
-/

variable {α : Type}

/-- The rows of a list that OFFSET {lit}`skip` and LIMIT {lit}`keep` take. {lit}`none` is no LIMIT.
For example, OFFSET 1 and LIMIT 2 take {lit}`[2, 3]` from {lit}`[1, 2, 3, 4]`. -/
def slice (skip : Nat) : Option Nat → List α → List α
  | none, l => l.drop skip
  | some n, l => (l.drop skip).take n

/-!
# The sample of a bag

A bag has no order. For a type with a total order, each bag has one sorted list of its rows:
its sample. {lit}`Bag.sample` computes it from the bag. A model can use it to show a bag, to
decide the equality of two bags by the sort of a list of each and a comparison of the sorted
lists, and to list the choices of a bag in a fixed order. The sample is not an order that SQLite
promises: a claim about the sample is a claim about the sorted rows.

The sort is an insertion sort ({lit}`stableSort`). It uses only structural recursion, so the
kernel can evaluate it. {name}`List.mergeSort` uses well-founded
recursion, and {lit}`decide` does not reduce it.
-/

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

/-- A Boolean order with exactly one sorted permutation of each list: total, transitive and
antisymmetric. For example, the order {lit}`≤` of natural numbers. -/
structure SortOrder (α : Type) where
  /-- {lit}`le a b`: {lit}`a` can come before {lit}`b`. -/
  le : α → α → Bool
  /-- For all {lit}`a` and {lit}`b`: {lit}`le a b` or {lit}`le b a`. -/
  total : ∀ a b, le a b || le b a
  /-- For all {lit}`a`, {lit}`b` and {lit}`c`: if {lit}`le a b` and {lit}`le b c`, then {lit}`le a c`. -/
  trans : ∀ a b c, le a b → le b c → le a c
  /-- For all {lit}`a` and {lit}`b`: if {lit}`le a b` and {lit}`le b a`, then {lit}`a = b`. -/
  antisymm : ∀ a b, le a b → le b a → a = b

/-- For each sort order {lit}`o` and all lists {lit}`l` and {lit}`m`: if {lit}`l` is a permutation of {lit}`m`, then
the sorts of {lit}`l` and {lit}`m` are equal.
Proof sketch: the two sorts are sorted permutations of each other, and an antisymmetric order
has only one sorted permutation of a list ({name}`List.Perm.eq_of_pairwise`). -/
theorem SortOrder.stableSort_eq_of_perm (o : SortOrder α) {l m : List α} (p : l.Perm m) :
    stableSort o.le l = stableSort o.le m :=
  List.Perm.eq_of_pairwise (fun a b _ _ => o.antisymm a b)
    (stableSort_sorted o.le o.trans o.total l) (stableSort_sorted o.le o.trans o.total m)
    (((stableSort_perm o.le l).trans p).trans (stableSort_perm o.le m).symm)

/-- Check each adjacent pair with the Boolean relation {lit}`le`. For example, a strict
order rejects two equal neighbors. Use {name}`List.Pairwise` for the full specification. -/
def adjacent (le : α → α → Bool) : List α → Bool
  | [] | [_] => true
  | a :: b :: rest => le a b && adjacent le (b :: rest)

/-- For any transitive relation, the adjacent test succeeds exactly when each earlier
element relates to every later one. Induct on the list and use transitivity to extend
the first comparison to the rest of the list. -/
theorem adjacent_iff_pairwise {le : α → α → Bool}
    (trans : ∀ a b c, le a b → le b c → le a c) :
    ∀ l : List α, adjacent le l = true ↔ l.Pairwise (le · ·)
  | [] => by simp [adjacent]
  | [_] => by simp [adjacent]
  | a :: b :: rest => by
    rw [adjacent, Bool.and_eq_true, List.pairwise_cons, adjacent_iff_pairwise trans (b :: rest)]
    refine ⟨fun ⟨ab, tail⟩ => ⟨?_, tail⟩, fun ⟨head, tail⟩ => ⟨head b List.mem_cons_self, tail⟩⟩
    intro x hx
    rcases List.mem_cons.mp hx with rfl | mem
    · exact ab
    · exact trans a b x ab ((List.pairwise_cons.mp tail).1 x mem)

/-- Reuse an ordered input, such as a scan in rowid order. Otherwise use
{name}`List.mergeSort`. Use {name}`stableSort` to specify the order of tied rows. -/
def sortIfNeeded (le : α → α → Bool) (xs : List α) : List α :=
  if adjacent le xs then xs else xs.mergeSort le

/-- For every transitive comparator and every list, {name}`sortIfNeeded` gives the
merge sort result. Merge sort preserves a list that passes the adjacent test. -/
theorem sortIfNeeded_eq {le : α → α → Bool}
    (trans : ∀ a b c, le a b → le b c → le a c) (xs : List α) :
    sortIfNeeded le xs = xs.mergeSort le := by
  unfold sortIfNeeded
  split
  · rename_i h
    exact (List.mergeSort_of_pairwise ((adjacent_iff_pairwise trans xs).mp h)).symm
  · rfl

namespace Bag

/-- The sample of a bag: its rows sorted by {lit}`o`. For example, with the order of natural
numbers, the sample of the bag of {lit}`[3, 1, 2, 1]` is {lit}`[1, 1, 2, 3]`. The sample is not an
order that SQLite promises: SQLite can give the rows of the bag in any order. A claim about the
sample is a claim about the sorted rows. -/
def sample (o : SortOrder α) : Bag α → List α :=
  Quotient.lift (stableSort o.le) fun _ _ p => o.stableSort_eq_of_perm p

/-- For any bag order and list, both algorithms give the same sorted permutation.
Antisymmetry makes that permutation unique. -/
private theorem sampleSort_eq (o : SortOrder α) (xs : List α) :
    stableSort o.le xs = sortIfNeeded o.le xs := by
  rw [sortIfNeeded_eq o.trans]
  exact List.Perm.eq_of_pairwise (fun a b _ _ => o.antisymm a b)
    (stableSort_sorted o.le o.trans o.total xs)
    (List.pairwise_mergeSort o.trans o.total xs)
    ((stableSort_perm o.le xs).trans (List.mergeSort_perm xs o.le).symm)

/-- Compiled version of {name}`sample`. It reuses an ordered list, including repeated
equal rows. Use {name}`sample` for statements about the bag. -/
def sampleFast (o : SortOrder α) : Bag α → List α :=
  Quotient.lift (sortIfNeeded o.le) fun a b p => by
    rw [← sampleSort_eq, ← sampleSort_eq]
    exact o.stableSort_eq_of_perm p

/-- For all element types, orders and bags, {name}`sample` and {name}`sampleFast`
return the same list. Reduce the bag to a representative and use uniqueness of the sort. -/
@[csimp] theorem sample_eq_sampleFast : @sample = @sampleFast := by
  funext α o b
  induction b using Bag.induction_on with
  | of_list l => exact sampleSort_eq o l

/-- For each sort order {lit}`o` and bag {lit}`b`: the bag of the sample of {lit}`b` is {lit}`b`.
Proof sketch: the sample of the bag of {lit}`l` is the sort of {lit}`l`, a permutation of {lit}`l`. -/
theorem ofList_sample (o : SortOrder α) (b : Bag α) : ofList (b.sample o) = b := by
  induction b using induction_on with
  | of_list l => exact ofList_eq_iff.mpr (stableSort_perm o.le l)

/-- For each sort order {lit}`o` and all bags {lit}`b` and {lit}`c`: {lit}`b` and {lit}`c` have the same sample if and
only if {lit}`b = c`.
Proof sketch: each bag is the bag of its sample, so equal samples give equal bags. -/
theorem sample_eq_iff (o : SortOrder α) (b c : Bag α) : b.sample o = c.sample o ↔ b = c :=
  ⟨fun same => by rw [← ofList_sample o b, same, ofList_sample], fun same => same ▸ rfl⟩

/-- The equality of bags, decided through their samples. A type with a sort order can use it
as its instance. The kernel then sorts a list of each bag and compares the sorted lists. -/
def decEqBySample [DecidableEq α] (o : SortOrder α) : DecidableEq (Bag α) := fun b c =>
  decidable_of_iff (b.sample o = c.sample o) (sample_eq_iff o b c)

end Bag

end Belay.Sqlite.Model.Bags
