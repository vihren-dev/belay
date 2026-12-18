module

public import Belay.Sqlite.Model.Bags.Bag
import Belay.Sqlite.Model.Bags.Ranked

public section

set_option doc.verso true

/-!
# LIMIT without ORDER BY

{lit}`Bag.take n b` keeps {lit}`n` rows of {lit}`b`. SQLite chooses which ones: the rows are the first {lit}`n`
of an arrangement. The rows can differ from one permitted bag to another, but each has the same
number of rows. A sub-bag of the right size is exactly a possible result ({lit}`take_iff`).
-/

namespace Belay.Sqlite.Model.Bags

namespace Bag
variable {α β : Type}

/-- LIMIT without ORDER BY: as many rows as the limit allows. SQLite chooses which ones. For
example, LIMIT 1 on the bag of {lit}`[a, b]` permits the bag of {lit}`[a]` and the bag of {lit}`[b]`. -/
def take (n : Nat) (b : Bag α) : ND (Bag α) := (fun l => ofList (l.take n)) <$> b.arrange

/-- A sub-bag: {lit}`c` is a sub-bag of {lit}`b` when {lit}`b` is the union of {lit}`c` and some bag {lit}`d`. -/
@[expose] def Sub (c b : Bag α) : Prop := ∃ d, b = c ++ d

/-- An aggregate that reads its rows in an order SQLite does not promise, as {lit}`group_concat`
without ORDER BY does. -/
def aggregate {β : Type} (f : List α → β) (b : Bag α) : ND β := f <$> b.arrange

/-!
# DISTINCT under a collation

DISTINCT keeps one row of each class of rows that a collation calls the same. When a class
holds different rows, for example 'a' and 'A' under NOCASE, the row that SQLite keeps depends
on the order of the rows. When the collation identifies only equal rows, DISTINCT is
deterministic.
-/

/-- One step of {lit}`firstOfEach`: keep {lit}`x` when no kept row is in the class of {lit}`x`. -/
def keepFirst (same : α → α → Bool) (kept : List α) (x : α) : List α :=
  if kept.any (same · x) then kept else kept ++ [x]

/-- One row of each class under {lit}`same`, in arrangement order: the first row of each class. -/
def firstOfEach (same : α → α → Bool) (l : List α) : List α :=
  l.foldl (keepFirst same) []

/-- DISTINCT under a collation: one row of each class. Which row SQLite keeps depends on the
arrangement that its plan produces. For example, under NOCASE the bag of {lit}`['a', 'A']`
gives the bag of {lit}`['a']` or the bag of {lit}`['A']`. Without a collation, use {lit}`(· == ·)`. -/
def distinct (same : α → α → Bool) (b : Bag α) : ND (Bag α) :=
  (fun l => ofList (firstOfEach same l)) <$> b.arrange

/-!
# The rows that DISTINCT can keep

{name}`Belay.Sqlite.Model.Bags.Bag.distinct` keeps the first row of each class in an arrangement
of the bag. Its possible results are exactly the bags of picks of the rows: the
lists that keep one row of each class, when the collation calls each row the same as itself.
-/

variable (same : α → α → Bool)

/-- {lit}`p` is a pick of the rows {lit}`l` under {lit}`same`: no row of {lit}`p` is the same as a later
row of {lit}`p`, each row of {lit}`p` is a row of {lit}`l`, and for each row {lit}`z` of {lit}`l` some row
{lit}`w` of {lit}`p` has {lit}`same w z`. -/
@[expose] def IsPick (l p : List α) : Prop :=
  p.Pairwise (fun a b => same a b = false) ∧ (∀ a ∈ p, a ∈ l) ∧ ∀ z ∈ l, ∃ w ∈ p, same w z = true

/-- For all lists {lit}`m` and {lit}`kept`: if each row of {lit}`m` is the same as itself and no row of
{lit}`kept` is the same as a later row of {lit}`kept`, then for the fold {lit}`r` of {name}`keepFirst`
over {lit}`m` from {lit}`kept`:
- no row of {lit}`r` is the same as a later row of {lit}`r`;
- each row of {lit}`r` is a row of {lit}`kept` or of {lit}`m`;
- each row of {lit}`kept` is a row of {lit}`r`;
- for each row {lit}`z` of {lit}`m`, some row {lit}`w` of {lit}`r` has {lit}`same w z`.
Proof sketch: induction on {lit}`m`. A step keeps {lit}`x` only when no kept row is the same as
{lit}`x`, and a step that skips {lit}`x` has a kept row that is the same as {lit}`x`. -/
theorem foldl_keepFirst_facts : ∀ (m kept : List α), (∀ x ∈ m, same x x = true) →
    kept.Pairwise (fun a b => same a b = false) →
      (m.foldl (keepFirst same) kept).Pairwise (fun a b => same a b = false) ∧
      (∀ a ∈ m.foldl (keepFirst same) kept, a ∈ kept ∨ a ∈ m) ∧
      (∀ a ∈ kept, a ∈ m.foldl (keepFirst same) kept) ∧
      ∀ z ∈ m, ∃ w ∈ m.foldl (keepFirst same) kept, same w z = true
  | [], kept, _, pw => ⟨pw, fun a h => .inl h, fun _ h => h, by simp⟩
  | x :: m, kept, refl, pw => by
    have step : (keepFirst same kept x).Pairwise (fun a b => same a b = false) ∧
        (∀ a ∈ keepFirst same kept x, a ∈ kept ∨ a = x) ∧
        (∀ a ∈ kept, a ∈ keepFirst same kept x) ∧ ∃ w ∈ keepFirst same kept x, same w x = true := by
      unfold keepFirst
      split
      · rename_i h
        exact ⟨pw, fun a h => .inl h, fun _ h => h, List.any_eq_true.mp h⟩
      · rename_i h
        have fresh : ∀ a ∈ kept, same a x = false := fun a ha => by
          simpa using List.any_eq_false.mp (by simpa using h) a ha
        refine ⟨List.pairwise_append.mpr ⟨pw, List.pairwise_singleton _ _, fun a ha b hb => ?_⟩,
          fun a ha => by simpa using ha, fun a ha => by simp [ha],
          ⟨x, by simp, refl x (List.mem_cons_self ..)⟩⟩
        rw [List.mem_singleton.mp hb]
        exact fresh a ha
    obtain ⟨pw', mem', keeps', ⟨w, hw, wx⟩⟩ := step
    obtain ⟨pwr, memr, keepsr, covr⟩ :=
      foldl_keepFirst_facts m _ (fun y hy => refl y (List.mem_cons_of_mem _ hy)) pw'
    refine ⟨pwr, fun a ha => ?_, fun a ha => keepsr a (keeps' a ha), fun z hz => ?_⟩
    · rcases memr a ha with h | h
      · rcases mem' a h with h | rfl
        · exact .inl h
        · exact .inr (List.mem_cons_self ..)
      · exact .inr (List.mem_cons_of_mem _ h)
    · rcases List.mem_cons.mp hz with rfl | h
      · exact ⟨w, keepsr w hw, wx⟩
      · exact covr z h

/-!
# The results of DISTINCT on a list

A model that reads its rows as a list lists the results of
{name}`Belay.Sqlite.Model.Bags.Bag.distinct` with {lit}`distinctResults`: one row of the class of
the first row, then the picks of the rows of the other classes. The law needs a collation that
is an equivalence on the rows.
-/

/-- The picks of the rows {lit}`l` under {lit}`same`, for at most {lit}`fuel` rows: each row {lit}`y` of
the class of the first row {lit}`x`, followed by each pick of the rows that are not the same as
{lit}`x`. The fuel makes the recursion structural, so the kernel can evaluate it. For example,
with the equality of the first letter, the picks of {lit}`[ab, ac, b]` are {lit}`[ab, b]` and
{lit}`[ac, b]`. -/
def picksWithin : Nat → List α → List (List α)
  | _, [] => [[]]
  | 0, _ :: _ => []
  | fuel + 1, x :: xs =>
    (x :: xs.filter (same x)).flatMap fun y =>
      (picksWithin fuel (xs.filter fun z => !same x z)).map (y :: ·)

/-- The bags of the picks of {lit}`l` under {lit}`same`, each once. When {lit}`same` is an equivalence on
the rows of {lit}`l` (reflexive, symmetric and transitive), these are the results of DISTINCT under
{lit}`same` on the bag of the rows of {lit}`l` ({lit}`mem_distinctResults`). For another {lit}`same`, the
list can miss results that other arrangements of the rows give. Without a collation, use
{lit}`(· == ·)` of a type whose {lit}`==` is lawful: each class then has equal rows, and the one
result is the bag of the rows without duplicates. -/
def distinctResults [DecidableEq (Bag α)] (l : List α) : List (Bag α) :=
  ((picksWithin same l.length l).map ofList).eraseDups

/-!
# GROUP BY over a bag

{lit}`Bag.groupBy same equivalence b` splits the bag {lit}`b` into its groups: the classes of an
equivalence {lit}`same` that the caller gives, each a non-empty bag. The groups have no order and
no key. A function on bags must give one value for each arrangement of its bag, and the groups
of an arbitrary relation depend on the arrangement, so the definition takes the proof that
{lit}`same` is an equivalence. On the bag of a list, the groups are the rows of the list in the
class of the first row of each class ({name}`Belay.Sqlite.Model.Bags.Bag.firstOfEach`).
-/

/-- For each Boolean comparison {lit}`same` and list {lit}`l` whose rows are each the same as
themselves: the rows that {name}`firstOfEach` keeps are a pick of {lit}`l` ({name}`IsPick`):
- no two kept rows compare true, in list order,
- each kept row is a row of {lit}`l`, and
- for each row {lit}`z` of {lit}`l`, there is a kept row {lit}`w` for which {lit}`same w z` is true.

Proof sketch: the fold invariant {name}`foldl_keepFirst_facts`, applied with an empty initial
list, supplies the three properties of a pick. -/
theorem firstOfEach_isPick (l : List α) (refl : ∀ x ∈ l, same x x = true) :
    IsPick same l (firstOfEach same l) := by
  obtain ⟨pw, mem, -, cov⟩ := foldl_keepFirst_facts same l [] refl .nil
  exact ⟨pw, fun a ha => (mem a ha).resolve_left List.not_mem_nil, cov⟩

/-- For all lists {lit}`l`, {lit}`m` and {lit}`p`: if {lit}`m` is a permutation of {lit}`l` and
{lit}`p` is a pick of {lit}`l`, then {lit}`p` is a pick of {lit}`m`: a pick reads only the members
of the rows. -/
theorem IsPick.perm {l m p : List α} (lm : l.Perm m) (h : IsPick same l p) : IsPick same m p :=
  ⟨h.1, fun a ha => lm.mem_iff.mp (h.2.1 a ha), fun z hz => h.2.2 z (lm.mem_iff.mpr hz)⟩

/-- For each equivalence {lit}`same`, each function {lit}`g` that gives one value on each class, and
all lists {lit}`p`, {lit}`l` and {lit}`q`: if {lit}`p` and {lit}`q` are picks of {lit}`l`, then the
values of {lit}`g` on {lit}`p` are a permutation of its values on {lit}`q`. Two picks keep one row
of each class, so they differ only in the row and the order of each class.
Proof sketch: induction on {lit}`p`. The first row {lit}`x` of {lit}`p` has a row {lit}`w` of
{lit}`q` in its class. The other rows of {lit}`p` and of {lit}`q` are picks of the rows of {lit}`l`
outside the class of {lit}`x`, and {lit}`g x = g w`. -/
theorem pick_map_perm (equivalence : Equivalence fun a b => same a b = true) (g : α → β)
    (keeps : ∀ a b, same a b = true → g a = g b) :
    ∀ (p l q : List α), IsPick same l p → IsPick same l q → (p.map g).Perm (q.map g)
  | [], l, q, ⟨_, _, covp⟩, ⟨_, memq, _⟩ => by
    have empty : q = [] := List.eq_nil_iff_forall_not_mem.mpr fun a ha => by
      obtain ⟨w, hw, _⟩ := covp a (memq a ha)
      exact absurd hw List.not_mem_nil
    simp [empty]
  | x :: ps, l, q, ⟨pwp, memp, covp⟩, ⟨pwq, memq, covq⟩ => by
    have flip : ∀ {a b}, same a b = false → same b a = false := fun {a b} h => by
      cases e : same b a
      · rfl
      · exact absurd (equivalence.symm e) (by simp [h])
    obtain ⟨w, hw, wx⟩ := covq x (memp x (List.mem_cons_self ..))
    obtain ⟨s, t, rfl⟩ := List.append_of_mem hw
    obtain ⟨wfresh, pwst⟩ := List.pairwise_cons.mp ((List.pairwise_middle flip).mp pwq)
    obtain ⟨xfresh, pwps⟩ := List.pairwise_cons.mp pwp
    have outside : ∀ a, same w a = false → same x a = false := fun a h => by
      cases e : same x a
      · rfl
      · exact absurd (equivalence.trans wx e) (by simp [h])
    have restp : IsPick same (l.filter fun z => !same x z) ps := by
      refine ⟨pwps, fun a ha => ?_, fun z hz => ?_⟩
      · simp [memp a (List.mem_cons_of_mem _ ha), xfresh a ha]
      · obtain ⟨zl, zx⟩ := by simpa using hz
        obtain ⟨v, hv, vz⟩ := covp z zl
        rcases List.mem_cons.mp hv with rfl | hv
        · exact absurd vz (by simp [zx])
        · exact ⟨v, hv, vz⟩
    have restq : IsPick same (l.filter fun z => !same x z) (s ++ t) := by
      refine ⟨pwst, fun a ha => ?_, fun z hz => ?_⟩
      · have al : a ∈ l :=
          memq a (List.mem_append.mpr ((List.mem_append.mp ha).imp id (List.mem_cons_of_mem _)))
        simp [al, outside a (wfresh a ha)]
      · obtain ⟨zl, zx⟩ := by simpa using hz
        obtain ⟨v, hv, vz⟩ := covq z zl
        rcases List.mem_append.mp hv with hv | hv
        · exact ⟨v, List.mem_append_left _ hv, vz⟩
        · rcases List.mem_cons.mp hv with rfl | hv
          · exact absurd (equivalence.trans (equivalence.symm wx) vz) (by simp [zx])
          · exact ⟨v, List.mem_append_right _ hv, vz⟩
    have ih := pick_map_perm equivalence g keeps ps _ (s ++ t) restp restq
    rw [List.map_cons, keeps w x wx |>.symm, List.map_append, List.map_cons]
    exact (ih.cons (g w)).trans (by rw [List.map_append]; exact List.perm_middle.symm)

/-- For each equivalence {lit}`same`, all rows {lit}`r` and {lit}`r'` with {lit}`same r r'`, and
each list {lit}`l`: the rows of {lit}`l` in the class of {lit}`r` are the rows in the class of
{lit}`r'`.
Proof sketch: symmetry and transitivity of {lit}`same` make the two filter predicates agree on
each row. -/
theorem filter_same_eq (equivalence : Equivalence fun a b => same a b = true) {r r' : α}
    (h : same r r' = true) (l : List α) : l.filter (same r) = l.filter (same r') :=
  List.filter_congr fun y _ => by
    cases h₁ : same r y <;> cases h₂ : same r' y
    · rfl
    · exact absurd (equivalence.trans h h₂) (by simp [h₁])
    · exact absurd (equivalence.trans (equivalence.symm h) h₁) (by simp [h₂])
    · rfl

/-- The groups of a bag under an equivalence {lit}`same`: one non-empty bag for each class of rows.
A group has no key, and the groups have no order. For example, under {lit}`same` of the last digit,
the bag of {lit}`[1, 11, 2]` has the groups {lit}`{1, 11}` and {lit}`{2}`. Without GROUP BY, an
aggregate query has one group of all rows, also when it has no rows: that is not this function. -/
def groupBy (equivalence : Equivalence fun a b => same a b = true) : Bag α → Bag (Bag α) :=
  Quotient.lift (fun l => ofList ((firstOfEach same l).map fun r => ofList (l.filter (same r))))
    fun l m (p : l.Perm m) => by
      have refl : ∀ x, same x x = true := equivalence.refl
      have g_eq : (fun r => ofList (l.filter (same r))) = fun r => ofList (m.filter (same r)) :=
        funext fun r => ofList_eq_iff.mpr (p.filter _)
      refine ofList_eq_iff.mpr ?_
      rw [g_eq]
      exact pick_map_perm same equivalence _
        (fun a b h => congrArg ofList (filter_same_eq same equivalence h m))
        _ m _ ((firstOfEach_isPick same l fun x _ => refl x).perm same p)
        (firstOfEach_isPick same m fun x _ => refl x)

/-!
# The results of LIMIT on a list

{name}`Belay.Sqlite.Model.Bags.Bag.take` gives the meaning of LIMIT on a bag. A model that reads
its rows as a list lists the same results with {lit}`subBagsOf`: the bags of the sublists of the
right length, each bag once.
-/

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

/-- The results of LIMIT {lit}`n` on the bag of the rows of {lit}`l`, each once: the bags of the
sublists of {lit}`l` with {lit}`min n l.length` rows. For example, LIMIT 1 on the rows
{lit}`[a, a, b]` gives the bags of {lit}`[a]` and {lit}`[b]`. The order of the results follows
the order of {lit}`l`. The decision of equality of bags removes the repeated results. -/
def subBagsOf [DecidableEq (Bag α)] (n : Nat) (l : List α) : List (Bag α) :=
  ((sublistsOfLength (min n l.length) l).map ofList).eraseDups

end Bag

end Belay.Sqlite.Model.Bags
