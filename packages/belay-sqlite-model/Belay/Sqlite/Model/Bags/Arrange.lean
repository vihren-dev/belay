import Belay.Sqlite.Model.Bags.Algebra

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
@[simp] theorem arrange_apply (b : Bag α) (l : List α) : b.arrange l ↔ ofList l = b := Iff.rfl

/-- For each bag {lit}`b`: there is at least one arrangement of {lit}`b`.
Proof sketch: each class of the quotient has a list in it ({name}`Quotient.exists_rep`). -/
theorem arrange_nonempty (b : Bag α) : ∃ l, b.arrange l :=
  Quotient.exists_rep b

/-- For all lists {lit}`l` and {lit}`m`: {lit}`m` is an arrangement of the bag of {lit}`l` if and only if {lit}`m` is
a permutation of {lit}`l`.
Proof sketch: {name}`ofList_eq_iff`. -/
theorem arrange_ofList_iff {l m : List α} : (ofList l).arrange m ↔ m.Perm l :=
  ofList_eq_iff

/-- For each list function {lit}`f` that gives equal results on permutations, and each bag {lit}`b`:
{lit}`f` applied to an arbitrary arrangement of {lit}`b` is deterministic. Its one result is the value
of {lit}`f` on any list of {lit}`b`. Examples are {lit}`count` and the sum of integers without overflow.
SQLite's {lit}`min` and {lit}`max` are examples only when the values that compare equal at the extremum
are identical: under NOCASE, {lit}`max` of {lit}`a` and {lit}`A` depends on the order.
Proof sketch: on the bag of a list {lit}`l`, each arrangement is a permutation of {lit}`l`, so
{lit}`f` gives on it the value of {lit}`f l`; and {lit}`l` itself is an arrangement. -/
theorem map_arrange_of_perm (f : List α → β) (h : ∀ l m, l.Perm m → f l = f m) (b : Bag α) :
    f <$> b.arrange = pure (Quotient.lift f h b) := by
  induction b using induction_on with
  | of_list l =>
    refine ND.ext fun v => ⟨?_, fun eq => ⟨l, rfl, eq⟩⟩
    rintro ⟨m, eq, rfl⟩
    exact h _ _ (ofList_eq_iff.mp eq)

/-- For each function {lit}`f` and all lists {lit}`l` and {lit}`L`: if {lit}`L` is a permutation of {lit}`l.map f`,
then {lit}`L` is the map of a permutation of {lit}`l`.
Proof sketch: induction on the permutation from {lit}`l.map f` to {lit}`L`, for each source list whose
map is the start of the permutation. A step that keeps the first value keeps the first row; a
swap of two values swaps the two rows that map to them, so rows with equal values are never
confused; a composition of two steps composes the permutations of the rows. -/
theorem exists_perm_of_perm_map (f : α → β) {l : List α} {L : List β}
    (p : (l.map f).Perm L) : ∃ l' : List α, l'.Perm l ∧ l'.map f = L := by
  suffices ∀ {L₁ L₂ : List β}, L₁.Perm L₂ →
      ∀ l : List α, l.map f = L₁ → ∃ l' : List α, l'.Perm l ∧ l'.map f = L₂
    from this p l rfl
  intro L₁ L₂ p
  induction p with
  | nil => intro l e; exact ⟨l, .refl _, e⟩
  | cons x _ ih =>
    intro l e
    obtain ⟨y, l₀, rfl, rfl, rfl⟩ := List.map_eq_cons_iff.mp e
    obtain ⟨l₀', p₀, e₀⟩ := ih l₀ rfl
    exact ⟨y :: l₀', p₀.cons y, by simp [e₀]⟩
  | swap x y _ =>
    intro l e
    obtain ⟨b, l₁, rfl, rfl, e₁⟩ := List.map_eq_cons_iff.mp e
    obtain ⟨a, l₀, rfl, rfl, rfl⟩ := List.map_eq_cons_iff.mp e₁
    exact ⟨a :: b :: l₀, .swap b a l₀, rfl⟩
  | trans _ _ ih₁ ih₂ =>
    intro l e
    obtain ⟨l₁, p₁, e₁⟩ := ih₁ l e
    obtain ⟨l₂, p₂, e₂⟩ := ih₂ l₁ e₁
    exact ⟨l₂, p₂.trans p₁, e₂⟩

/-- For each function {lit}`f` and bag {lit}`b`: the arrangements of the mapped bag are the maps of the
arrangements of {lit}`b`. A projection commutes with the choice of an order.
Proof sketch: on the bag of a list {lit}`l`: a permutation of {lit}`l.map f` is the map of a
permutation of {lit}`l` ({name}`exists_perm_of_perm_map`), and the map of a permutation of {lit}`l`
is a permutation of {lit}`l.map f`. -/
theorem arrange_map (f : α → β) (b : Bag α) : (b.map f).arrange = List.map f <$> b.arrange := by
  induction b using induction_on with
  | of_list l =>
    refine ND.ext fun L => ⟨fun eq => ?_, ?_⟩
    · obtain ⟨l', p, rfl⟩ := exists_perm_of_perm_map f (ofList_eq_iff.mp eq).symm
      exact ⟨l', ofList_eq_iff.mpr p, rfl⟩
    · rintro ⟨l', eq, rfl⟩
      exact ofList_eq_iff.mpr ((ofList_eq_iff.mp eq).map f)

/-- For each bag {lit}`b` and list {lit}`l` of {lit}`b`: every member of {lit}`l` is a member of {lit}`b`.
Proof sketch: the bag of the arrangement is {lit}`b`, and the members of the bag of a list are the
members of the list. -/
theorem mem_of_arrange {b : Bag α} {l : List α} (h : b.arrange l) {a : α} (m : a ∈ l) :
    a ∈ b := by
  rw [← (arrange_apply b l).mp h]
  exact m

end Bag

end Belay.Sqlite.Model.Bags
