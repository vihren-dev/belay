import BelaySqlite.DecisionLaws
import BelaySqlite.ReadOrder

set_option doc.verso true

/-! Characterize both the possible orders and the stable replay. Proofs use
positions rather than equality of values, so no decidable equality is required. -/

namespace BelaySqlite.Read
open BelayFoundations.Exec

variable {α β : Type}

/-- An arrangement concatenates one permutation of each group in order.
With no groups only the empty list qualifies. For a single group this permits
every permutation, retaining repeated occurrences. -/
def Arranged : List (List α) → List α → Prop
  | [], ys => ys = []
  | g :: gs, ys => ∃ first rest, first.Perm g ∧ Arranged gs rest ∧ ys = first ++ rest

/-- At every public world a bounded choice reaches an end exactly when
some index leads to that end. Proof sketch: handle the singleton directly
and apply the hidden choice rule to every larger domain. -/
theorem allowed_chooseIndex (key : Decision) (last : Nat) (k : Fin (last + 1) → Program Ops β)
    (u : World Public) (e : End β) :
    allowed (chooseIndex key last k) u e ↔ ∃ i, allowed (k i) u e := by
  cases last with
  | zero =>
    constructor
    · exact fun h => ⟨0, h⟩
    · rintro ⟨i, h⟩
      have eq : i = 0 := Fin.ext (by omega)
      subst i; exact h
  | succ n =>
    change (Spec.choose (I := Public) (fun _ : Fin (n + 1 + 1) => True)).bind
      (fun i => allowed (k i)) u e ↔ _
    simp [Spec.choose_bind]

/-- At every public world and bound, zero replay continues at the first
index. Proof sketch: reduce the two possible domain shapes. -/
theorem replay_chooseIndex (key : Decision) (last : Nat) (k : Fin (last + 1) → Program Ops β)
    (u : World Public) :
    replay (world u (fun _ => 0)) (chooseIndex key last k) =
      replay (world u (fun _ => 0)) (k 0) := by
  cases last <;> rfl

/-- Every public world permits precisely the values in the nonempty list,
with no gap. Proof sketch: index witnesses are exactly membership witnesses. -/
theorem allowed_selectOne (key : Decision) (x : α) (xs : List α) (u : World Public) (e : End α) :
    allowed (selectOne key x xs) u e ↔ ∃ y, y ∈ x :: xs ∧ e = .value y := by
  rw [selectOne, allowed_chooseIndex]
  constructor
  · rintro ⟨i, h⟩
    exact ⟨_, List.get_mem (x :: xs) i, Eq.symm h⟩
  · rintro ⟨y, mem, rfl⟩
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp mem
    exact ⟨⟨i, hi⟩, rfl⟩

/-- In every public world zero replay selects the head.
Proof sketch: specialize {name}`replay_chooseIndex` to the list lookup. -/
theorem replay_selectOne (key : Decision) (x : α) (xs : List α) (u : World Public) :
    replay (world u (fun _ => 0)) (selectOne key x xs) = .value x := by
  rw [selectOne, replay_chooseIndex]
  rfl

/-- Inserting at the length of a prefix restores a split at any occurrence.
Proof sketch: induct on the prefix, keeping the suffix fixed. -/
private theorem restore (left right : List α) (x : α) :
    (left ++ right).insertIdx left.length x = left ++ x :: right := by
  induction left <;> simp_all

/-- In every public world a group reaches an end via its continuation
exactly when one permutation reaches that end. Proof sketch: induct on
the group. Insertion preserves the multiset. Conversely split any target
permutation at an occurrence of the head and cancel that occurrence. -/
theorem allowed_permuteThen (key : Decision) (xs : List α) (k : List α → Program Ops β)
    (u : World Public) (e : End β) :
    allowed (permuteThen key xs xs.length rfl k) u e ↔
      ∃ ys, ys.Perm xs ∧ allowed (k ys) u e := by
  induction xs generalizing key k with
  | nil => simp [permuteThen, List.perm_nil]
  | cons x xs ih =>
    rw [permuteThen, allowed_chooseIndex]
    simp only [List.length_cons, Nat.add_sub_cancel, ih]
    constructor
    · rintro ⟨i, ys, p, h⟩
      have bound : i.val ≤ ys.length := by rw [p.length_eq]; exact Nat.le_of_lt_succ i.isLt
      exact ⟨_, (List.perm_insertIdx x ys bound).trans (p.cons x), h⟩
    · rintro ⟨ys, p, h⟩
      obtain ⟨l, r, rfl⟩ := List.mem_iff_append.mp (p.mem_iff.mpr List.mem_cons_self)
      have rest := (List.perm_middle.symm.trans p).cons_inv
      have bound : l.length < xs.length + 1 := by rw [← rest.length_eq, List.length_append]; omega
      exact ⟨⟨l.length, bound⟩, l ++ r, rest, by rw [restore]; exact h⟩

/-- For every group and public world, zero replay passes the original group
to the continuation. Proof sketch: each insertion uses position zero. -/
theorem replay_permuteThen (key : Decision) (xs : List α) (k : List α → Program Ops β)
    (u : World Public) :
    replay (world u (fun _ => 0)) (permuteThen key xs xs.length rfl k) =
      replay (world u (fun _ => 0)) (k xs) := by
  induction xs generalizing key k with
  | nil => rfl
  | cons x xs ih =>
    rw [permuteThen, replay_chooseIndex]
    simp only [List.length_cons, Nat.add_sub_cancel, ih, Fin.val_zero, List.insertIdx_zero]

/-- For every public world a ranked continuation admits an end exactly
when some arrangement leads to it. Proof sketch: induct on the groups.
Split off the first group's permutation and prepend it to the remainder. -/
theorem allowed_arrangeThen (key : Decision) (groups : List (List α)) (k : List α → Program Ops β)
    (u : World Public) (e : End β) :
    allowed (arrangeThen key groups k) u e ↔
      ∃ ys, Arranged groups ys ∧ allowed (k ys) u e := by
  induction groups generalizing key k with
  | nil => simp [arrangeThen, Arranged]
  | cons g gs ih =>
    simp only [arrangeThen, allowed_permuteThen, ih, Arranged]
    constructor
    · rintro ⟨first, p, rest, a, h⟩
      exact ⟨_, ⟨first, rest, p, a, rfl⟩, h⟩
    · rintro ⟨_, ⟨first, rest, p, a, rfl⟩, h⟩
      exact ⟨first, p, rest, a, h⟩

/-- At every public world, zero replay passes the original concatenation
to the continuation. Proof sketch: apply {name}`replay_permuteThen` to
each successive group. -/
theorem replay_arrangeThen (key : Decision) (groups : List (List α)) (k : List α → Program Ops β)
    (u : World Public) :
    replay (world u (fun _ => 0)) (arrangeThen key groups k) =
      replay (world u (fun _ => 0)) (k groups.flatten) := by
  induction groups generalizing key k with
  | nil => rfl
  | cons g gs ih => simp only [arrangeThen, replay_permuteThen, ih, List.flatten_cons]

/-- At every public world and for any groups, the admitted ends are exactly
their arrangements as values. No gap is possible. Proof sketch: apply
{name}`allowed_arrangeThen` with the return continuation. -/
theorem allowed_arrange (key : Decision) (groups : List (List α)) (u : World Public)
    (e : End (List α)) :
    allowed (arrange key groups) u e ↔ ∃ ys, Arranged groups ys ∧ e = .value ys := by
  rw [arrange, allowed_arrangeThen]
  exact exists_congr fun _ => and_congr_right fun _ => eq_comm

/-- For any groups and public world, zero replay returns their concatenation
in input order. Proof sketch: specialize {name}`replay_arrangeThen`. -/
theorem replay_arrange (key : Decision) (groups : List (List α)) (u : World Public) :
    replay (world u (fun _ => 0)) (arrange key groups) = .value groups.flatten :=
  replay_arrangeThen key groups .ret u

end BelaySqlite.Read
