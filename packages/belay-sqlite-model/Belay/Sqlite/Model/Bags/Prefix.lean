module

public import Belay.Sqlite.Model.Bags.Ranked
import all Belay.Sqlite.Model.Bags.Bag

public section

set_option doc.verso true

/-! Inspect a finite prefix without enumerating the permutations of a tie group. -/

namespace Belay.Sqlite.Model.Bags.Ranked
variable {α : Type} [DecidableEq α]

/-- Consume one copy of each requested row from a tie group. -/
private def fits : List α → List α → Bool
  | [], _ => true
  | x :: xs, ys => decide (x ∈ ys) && fits xs (ys.erase x)

/-- A list fits a group exactly when some permutation starts with the list.
Proof sketch: move each requested row to the front and remove it once. -/
private theorem fits_iff (xs ys : List α) :
    fits xs ys = true ↔ ∃ zs, (xs ++ zs).Perm ys := by
  induction xs generalizing ys with
  | nil => exact ⟨fun _ => ⟨ys, .refl _⟩, fun _ => rfl⟩
  | cons x xs ih =>
    rw [fits, Bool.and_eq_true, decide_eq_true_eq, ih]
    constructor
    · rintro ⟨h, zs, p⟩
      exact ⟨zs, (p.cons x).trans (List.perm_cons_erase h).symm⟩
    · rintro ⟨zs, p⟩
      have h := p.mem_iff.mp (List.mem_cons_self (a := x) (l := xs ++ zs))
      exact ⟨h, zs, (p.trans (List.perm_cons_erase h)).cons_inv⟩

/-- Test the observed part of a group without choosing a representative order. -/
private def covers (xs : List α) : Bag α → Bool :=
  Quotient.lift (fits xs) fun _ _ p => Bool.eq_iff_iff.mpr (by
    simp only [fits_iff]
    exact exists_congr fun _ => ⟨fun h => h.trans p, fun h => h.trans p.symm⟩)

/-- Whether some arrangement of the ranked rows begins with the given rows.
For example, the groups {lit}`[{1}, {2, 3}]` admit {lit}`[1, 3]`. Use {name}`permits`
when the list must include every row. -/
def permitsPrefix : Ranked α → List α → Bool
  | [], xs => xs.isEmpty
  | g :: gs, xs =>
    if xs.isEmpty then true
    else covers (xs.take g.card) g && permitsPrefix gs (xs.drop g.card)

/-- Test whether a tie group contains at most one distinct row. -/
private def uniform : List α → Bool
  | [] => true
  | x :: xs => xs.all (fun y => decide (y = x))

/-- A list is uniform exactly when any two members agree. -/
private theorem uniform_iff (xs : List α) :
    uniform xs = true ↔ ∀ x ∈ xs, ∀ y ∈ xs, x = y := by
  cases xs with
  | nil => simp [uniform]
  | cons a xs =>
    simp only [uniform, List.all_eq_true, decide_eq_true_eq]
    constructor
    · intro h x hx y hy
      have eq : ∀ z ∈ a :: xs, z = a := by simpa using h
      exact (eq x hx).trans (eq y hy).symm
    · exact fun h x hx => h x (List.mem_cons_of_mem _ hx) a (by simp)

/-- Whether a tie group has at most one distinct row. Such a group has only one
arrangement, so any observed part is fixed regardless of the representative list. -/
private def fixedGroup : Bag α → Bool :=
  Quotient.lift uniform fun _ _ p => Bool.eq_iff_iff.mpr (by
    simp only [uniform_iff, List.Perm.mem_iff p])

/-- Whether taking the first {lit}`n` rows gives the same list in every arrangement.
Take all available rows for a larger count. For example, {lit}`[{1}, {2, 3}]` gives
a unique prefix of length one. Use zero to observe no rows. -/
def uniquePrefix : Ranked α → Nat → Bool
  | [], _ => true
  | g :: gs, n => n == 0 || (fixedGroup g && uniquePrefix gs (n - g.card))

/-- Whether all arrangements give the same list. For example, two copies
of the same row can appear in either order and still give one list. -/
def uniqueRows (r : Ranked α) : Bool := r.uniquePrefix r.toBag.card

end Belay.Sqlite.Model.Bags.Ranked
