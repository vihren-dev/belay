import Belay.Sqlite.Model.Bags.Arrange

set_option doc.verso true

/-!
# Ranked rows

ORDER BY ranks a bag into tie groups. The groups are in order, and the rows of one group are
a bag: SQLite may produce them in any order. A query without ORDER BY has one group.
-/

namespace Belay.Sqlite.Model.Bags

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
@[simp] theorem arrange_nil_apply (l : List α) : arrange ([] : Ranked α) l ↔ l = [] := Iff.rfl

/-- For each group {lit}`g`, groups {lit}`gs` and list {lit}`l`: {lit}`g :: gs` permits {lit}`l` if and only if {lit}`l` is
an arrangement of {lit}`g` followed by a list that {lit}`gs` permits.
Proof sketch: by the definition of {name}`Ranked.arrange`. -/
@[simp] theorem arrange_cons_apply (g : Bag α) (gs : Ranked α) (l : List α) :
    arrange (g :: gs) l ↔ ∃ l₁, g.arrange l₁ ∧ ∃ l₂, arrange gs l₂ ∧ l = l₁ ++ l₂ := Iff.rfl

/-- For each bag {lit}`g`: the ranking with the one group {lit}`g` permits the arrangements of {lit}`g`.
Proof sketch: the only list that the empty ranking permits is the empty list. -/
theorem arrange_singleton (g : Bag α) : arrange [g] = g.arrange :=
  ND.ext fun l => by simp

/-- For all rankings {lit}`r` and {lit}`r'` and each list {lit}`l`: {lit}`r ++ r'` permits {lit}`l` if and only if
{lit}`l` is a list that {lit}`r` permits followed by a list that {lit}`r'` permits.
Proof sketch: induction on {lit}`r`: a list of {lit}`g :: gs ++ r'` is a list of {lit}`g` followed
by a list of {lit}`gs ++ r'`, and the concatenation of lists is associative. -/
theorem arrange_append (r r' : Ranked α) (l : List α) :
    arrange (r ++ r') l ↔ ∃ l₁ l₂, arrange r l₁ ∧ arrange r' l₂ ∧ l = l₁ ++ l₂ := by
  induction r generalizing l with
  | nil => exact ⟨fun h => ⟨[], l, rfl, h, rfl⟩, fun ⟨_, _, e, h, el⟩ => by subst e el; exact h⟩
  | cons g gs ih =>
    simp only [List.cons_append, arrange_cons_apply, ih]
    constructor
    · rintro ⟨a, ha, _, ⟨m₁, m₂, hm₁, hm₂, rfl⟩, rfl⟩
      exact ⟨a ++ m₁, m₂, ⟨a, ha, m₁, hm₁, rfl⟩, hm₂, (List.append_assoc ..).symm⟩
    · rintro ⟨_, m₂, ⟨a, ha, m₁, hm₁, rfl⟩, hm₂, rfl⟩
      exact ⟨a, ha, m₁ ++ m₂, ⟨m₁, m₂, hm₁, hm₂, rfl⟩, List.append_assoc ..⟩

/-- For each ranking {lit}`r`: {lit}`r` permits at least one list.
Proof sketch: induction on {lit}`r`: each group has an arrangement ({name}`Bag.arrange_nonempty`). -/
theorem arrange_nonempty (r : Ranked α) : ∃ l, r.arrange l := by
  induction r with
  | nil => exact ⟨[], rfl⟩
  | cons g gs ih =>
    obtain ⟨l₁, h₁⟩ := g.arrange_nonempty
    obtain ⟨l₂, h₂⟩ := ih
    exact ⟨l₁ ++ l₂, l₁, h₁, l₂, h₂, rfl⟩

/-- For each ranking {lit}`r` and list {lit}`l`: if {lit}`r` permits {lit}`l`, then {lit}`l` is an arrangement of the
bag of all rows of {lit}`r`.
Proof sketch: induction on {lit}`r`: the bag of a list of a group followed by a list of the other
groups is the union of the group and of the other rows. -/
theorem arrange_toBag {r : Ranked α} {l : List α} (h : r.arrange l) : r.toBag.arrange l := by
  induction r generalizing l with
  | nil => rw [(arrange_nil_apply l).mp h]; rfl
  | cons g gs ih =>
    obtain ⟨l₁, h₁, l₂, h₂, rfl⟩ := h
    simp only [Bag.arrange_apply] at h₁ ih ⊢
    rw [← Bag.ofList_append, h₁, ih h₂]
    rfl

/-- For each list of lists {lit}`gs`: the groups of the lists of {lit}`gs`, each as a bag, permit
the concatenation of {lit}`gs`.
Proof sketch: induction on {lit}`gs`: each list is an arrangement of its bag. -/
theorem arrange_map_ofList (gs : List (List α)) : arrange (gs.map Bag.ofList) gs.flatten := by
  induction gs with
  | nil => rfl
  | cons g gs ih => exact ⟨g, rfl, gs.flatten, ih, rfl⟩

/-- For each ranking {lit}`r`, list {lit}`l` and row {lit}`a`: if {lit}`r` permits {lit}`l`, then {lit}`a` is a row of
{lit}`r` if and only if {lit}`a` is in {lit}`l`, and {lit}`r` has as many rows as {lit}`l`. So a fact about the
rows of each permitted list is a fact about the bag of all rows ({name}`toBag`).
Proof sketch: {lit}`l` is an arrangement of the bag of all rows ({name}`arrange_toBag`). -/
theorem mem_toBag_of_arrange {r : Ranked α} {l : List α} (h : r.arrange l) (a : α) :
    (a ∈ r.toBag ↔ a ∈ l) ∧ r.toBag.card = l.length := by
  rw [← (Bag.arrange_apply _ _).mp (arrange_toBag h)]
  exact ⟨Bag.mem_ofList, Bag.card_ofList l⟩

/-- For each ranking {lit}`r` and row {lit}`a` of {lit}`r` (a member of {name}`toBag`): some list
that {lit}`r` permits has {lit}`a`. Then each fact about the rows of each permitted list applies to
{lit}`a`.
Proof sketch: {lit}`r` permits a list ({name}`arrange_nonempty`), which has the rows of
{lit}`r` ({name}`mem_toBag_of_arrange`). -/
theorem exists_arrange_of_mem_toBag {r : Ranked α} {a : α} (h : a ∈ r.toBag) : ∃ l, r.arrange l ∧ a ∈ l := by
  obtain ⟨l, arranged⟩ := arrange_nonempty r
  exact ⟨l, arranged, ((mem_toBag_of_arrange arranged a).1).mp h⟩

/-- For each function {lit}`f` and ranking {lit}`r`: the lists of the mapped ranking are the maps of the
lists of {lit}`r`. A projection commutes with the choice of an order.
Proof sketch: induction on {lit}`r`: for each group, the arrangements of the mapped group are the
maps of its arrangements ({name}`Bag.arrange_map`), and a map of a concatenation is the
concatenation of the maps. -/
theorem arrange_map (f : α → β) (r : Ranked α) :
    (r.map f).arrange = List.map f <$> r.arrange := by
  induction r with
  | nil => exact ND.ext fun l => by simp [map]
  | cons g gs ih =>
    refine ND.ext fun L => ?_
    have hg := congrFun (Bag.arrange_map f g)
    have hgs := congrFun ih
    simp only [map, List.map_cons, arrange_cons_apply, ND.map_apply] at hg hgs ⊢
    constructor
    · rintro ⟨l₁, h₁, l₂, h₂, rfl⟩
      obtain ⟨a, ha, rfl⟩ := (hg l₁).mp h₁
      obtain ⟨m, hm, rfl⟩ := (hgs l₂).mp h₂
      exact ⟨a ++ m, ⟨a, ha, m, hm, rfl⟩, (List.map_append ..).symm⟩
    · rintro ⟨_, ⟨a, ha, m, hm, rfl⟩, rfl⟩
      exact ⟨_, (hg _).mpr ⟨a, ha, rfl⟩, _, (hgs _).mpr ⟨m, hm, rfl⟩, List.map_append ..⟩

end Ranked

end Belay.Sqlite.Model.Bags
