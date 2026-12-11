module

public import Belay.Sqlite.Model.Bags.Ranked

public section

set_option doc.verso true

/-!
# A property of every arrangement

A claim about the rows in the order that SQLite gives them holds for each list that a bag or
ranked rows permit. {lit}`∀ l, b.arrange l → P l` and the same claim for ranked rows are
decidable when {lit}`P` is: the decision checks each permutation of a list of each group
({lit}`permutationsOf`). The number of permutations grows with the factorial of the size of a
group, so {lit}`decide` suits these claims only for small groups.
-/

namespace Belay.Sqlite.Model.Bags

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

end Belay.Sqlite.Model.Bags
