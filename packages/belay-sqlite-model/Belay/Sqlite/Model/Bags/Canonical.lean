module

public import Belay.Sqlite.Model.Bags.Ranked

public section

set_option doc.verso true

/-!
# A canonical form for ranked rows

Two rankings can permit the same lists: {lit}`[{a}, {a}]` and {lit}`[{a, a}]` both permit only
{lit}`[a, a]`. The canonical form `Ranked.canon` drops empty groups and splits each group whose
rows are all equal into groups of one row. Two rankings permit the same lists exactly when
their canonical forms are equal ({lit}`arrange_eq_iff_canon`, in `Bags.CanonicalLaws`).
-/

namespace Belay.Sqlite.Model.Bags

namespace Ranked
variable {α : Type} [DecidableEq α]

/-- Whether all rows of a list are equal. -/
def allEqual (l : List α) : Bool := l.all fun x => l.all fun y => x == y

/-- For each list {lit}`l`: {lit}`allEqual l` holds if and only if all rows of {lit}`l` are equal.
Proof sketch: {lit}`allEqual` is two nested {name}`List.all` calls, and their unfolding gives the two
universal quantifiers. -/
theorem allEqual_iff (l : List α) : allEqual l = true ↔ ∀ x ∈ l, ∀ y ∈ l, x = y := by
  simp [allEqual]

omit [DecidableEq α] in
/-- For all lists {lit}`l` and {lit}`m`: if all rows of {lit}`l` are equal and {lit}`m` is a permutation of {lit}`l`,
then {lit}`m = l`. Such a list is determined by its bag.
Proof sketch: a nonempty list whose rows are all equal is a list of copies of one row
({name}`List.eq_replicate_iff`), and a permutation of such a list is the same list
({name}`List.replicate_perm`). -/
theorem eq_of_perm_of_all_equal {l m : List α} (equal : ∀ x ∈ l, ∀ y ∈ l, x = y)
    (p : l.Perm m) : l = m := by
  cases l with
  | nil => exact p.nil_eq
  | cons a l' =>
    have hl : a :: l' = List.replicate (l'.length + 1) a :=
      List.eq_replicate_iff.mpr ⟨rfl, fun b hb => equal b hb a (by simp)⟩
    rw [hl] at p ⊢
    exact List.replicate_perm.mp p

/-- The canonical groups of a list of rows: one group of one row for each row when all rows
are equal (none for the empty list), else one group with all rows. -/
def canonGroupOfList (l : List α) : Ranked α :=
  if allEqual l then l.map fun x => Bag.ofList [x] else [Bag.ofList l]

/-- For all lists {lit}`l` and {lit}`m`: if {lit}`m` is a permutation of {lit}`l`, then they have the same
canonical groups.
Proof sketch: a permutation keeps the members, so the two lists are both all equal or both not. When
they are, they are the same list ({name}`eq_of_perm_of_all_equal`); when not, they give the same
bag. -/
theorem canonGroupOfList_perm {l m : List α} (p : l.Perm m) :
    canonGroupOfList l = canonGroupOfList m := by
  have same : allEqual l = allEqual m :=
    Bool.eq_iff_iff.mpr (by simp only [allEqual_iff, p.mem_iff])
  unfold canonGroupOfList
  rw [same]
  split
  · rename_i h
    rw [eq_of_perm_of_all_equal ((allEqual_iff l).mp (same ▸ h)) p]
  · rw [Bag.ofList_eq_iff.mpr p]

/-- The canonical groups of a tie group ({lit}`canonGroupOfList` of a list of the group). -/
def canonGroup (g : Bag α) : Ranked α :=
  Quotient.lift canonGroupOfList (fun _ _ p => canonGroupOfList_perm p) g

/-- The canonical form of ranked rows: no empty groups, and a group whose rows are all equal
is split into groups of one row. -/
def canon (r : Ranked α) : Ranked α := List.flatMap canonGroup r

omit [DecidableEq α] in
/-- A tie group in canonical form: it has one row, or it has two different rows. -/
@[expose] def GroupCanonical (g : Bag α) : Prop := g.card = 1 ∨ ∃ a ∈ g, ∃ b ∈ g, a ≠ b

end Ranked

/-!
# Observational equivalence of queries

An application reads one list of rows per run. Two queries are equivalent when they permit
the same lists. For results without ORDER BY this is equality of the sets of permitted bags.
For one deterministic ranking it is equality of canonical forms. For sets of rankings it is
weaker than equality of the sets of canonical forms.
-/

variable {α : Type}

/-- The lists that the application may read from a query's result. -/
def observe (m : ND (Ranked α)) : ND (List α) := m >>= Ranked.arrange

/-- Two queries are equivalent when they permit the same lists. -/
@[expose] def Equivalent (m₁ m₂ : ND (Ranked α)) : Prop := observe m₁ = observe m₂

end Belay.Sqlite.Model.Bags
