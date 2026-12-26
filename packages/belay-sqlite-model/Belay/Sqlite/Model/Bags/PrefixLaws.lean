module

public import Belay.Sqlite.Model.Bags.Prefix
import Belay.Sqlite.Model.Bags.ArrangeLaws
import Belay.Sqlite.Model.Bags.WindowMappingLaws
import Belay.Core.Nondeterminism
import all Belay.Sqlite.Model.Bags.Prefix
import all Belay.Sqlite.Model.Bags.Bag
import all Belay.Sqlite.Model.Bags.Ranked

public section

set_option doc.verso true

/-! Relate the two finite tests to full arrangements. -/

namespace Belay.Sqlite.Model.Bags.Ranked
variable {α : Type} [DecidableEq α]

/-- A group covers the requested rows exactly when it can start with them. -/
private theorem covers_iff (xs : List α) (g : Bag α) :
    covers xs g = true ↔ ∃ rest, Bag.ofList (xs ++ rest) = g := by
  induction g using Bag.induction_on with
  | of_list ys =>
    simp only [Bag.ofList_eq_iff]
    exact fits_iff xs ys

/-- For every ranking and list of observed rows, {name}`permitsPrefix` accepts the
list exactly when appending some suffix gives an {name}`arrange` result.
Proof sketch: split the observation at the size of the first group. An incomplete
group supplies the start of the missing suffix. A complete group leaves a prefix
for the remaining groups. -/
theorem permitsPrefix_iff (r : Ranked α) (xs : List α) :
    permitsPrefix r xs = true ↔ ∃ tail, r.arrange (xs ++ tail) := by
  induction r generalizing xs with
  | nil => simp [permitsPrefix, List.isEmpty_iff]
  | cons g gs ih =>
    rw [permitsPrefix]
    split
    · rename_i h
      rw [List.isEmpty_iff.mp h]
      exact iff_of_true rfl (arrange_nonempty _)
    rw [Bool.and_eq_true, covers_iff, ih]
    constructor
    · rintro ⟨⟨ys, eq⟩, zs, hz⟩
      by_cases h : xs.length ≤ g.card
      · rw [List.take_of_length_le h] at eq
        rw [List.drop_eq_nil_of_le h, List.nil_append] at hz
        exact ⟨ys ++ zs, xs ++ ys, eq, zs, hz, (List.append_assoc ..).symm⟩
      have size := congrArg Bag.card eq
      change (xs.take g.card ++ ys).length = g.card at size
      rw [List.length_append, List.length_take] at size
      have empty : ys = [] := List.length_eq_zero_iff.mp (by omega)
      rw [empty, List.append_nil] at eq
      exact ⟨zs, _, eq, _, hz, by
        change xs ++ zs = xs.take g.card ++ (xs.drop g.card ++ zs)
        rw [← List.append_assoc, List.take_append_drop]⟩
    · rintro ⟨tail, ys, hy, zs, hz, eq⟩
      have size : ys.length = g.card := congrArg Bag.card (Bag.arrange_apply .. |>.mp hy)
      by_cases h : xs.length ≤ g.card
      · have first := congrArg (List.take xs.length) eq
        rw [List.take_left, List.take_append_of_le_length (by omega)] at first
        rw [List.take_of_length_le h, List.drop_eq_nil_of_le h, first]
        exact ⟨⟨ys.drop xs.length, by rw [List.take_append_drop]; exact hy⟩, zs, hz⟩
      have first := congrArg (List.take g.card) eq
      have last := congrArg (List.drop g.card) eq
      rw [List.take_append_of_le_length (by omega), List.take_left' size] at first
      rw [List.drop_append_of_le_length (by omega), List.drop_left' size] at last
      exact ⟨⟨[], by rw [List.append_nil, first]; exact hy⟩, tail, last.symm ▸ hz⟩

/-- A uniform group has only one arrangement, since all its elements agree. -/
private theorem fixed_eq {g : Bag α} (fixed : fixedGroup g = true)
    {xs ys : List α} (hx : g.arrange xs) (hy : g.arrange ys) : xs = ys := by
  rw [← (Bag.arrange_apply ..).mp hx] at fixed hy
  have same := (uniform_iff xs).mp fixed
  have every (l : List α) : l.Pairwise (fun _ _ => True) := by
    induction l with
    | nil => exact .nil
    | cons _ _ ih => exact .cons (by simp) ih
  have perm := (Bag.arrange_ofList_iff.mp hy).symm
  exact List.Perm.eq_of_pairwise (le := fun _ _ => True)
    (fun x y h k _ _ => same x h y (perm.mem_iff.mpr k))
    (every xs) (every ys) perm

/-- For each ranking and count, {name}`uniquePrefix` is true exactly when any
two lists permitted by {name}`arrange` agree after {name}`List.take` at that count.
Proof sketch: every member of a tie group can be first. A positive count thus
requires the first group to be uniform. Cancel that group and use induction
on the remaining count and groups. -/
theorem uniquePrefix_iff (r : Ranked α) (n : Nat) :
    uniquePrefix r n = true ↔
      ∀ a b, r.arrange a → r.arrange b → List.take n a = List.take n b := by
  induction r generalizing n with
  | nil => simp [uniquePrefix]
  | cons g gs ih =>
    cases n with
    | zero => simp [uniquePrefix]
    | succ n =>
      simp only [uniquePrefix, Nat.succ_ne_zero, beq_iff_eq, Bool.or_eq_true, false_or,
        Bool.and_eq_true, ih]
      constructor
      · rintro ⟨fixed, rest⟩ _ _ ⟨xs, hx, a, ha, rfl⟩ ⟨ys, hy, b, hb, rfl⟩
        have size : xs.length = g.card := congrArg Bag.card (Bag.arrange_apply .. |>.mp hx)
        rw [← fixed_eq fixed hx hy, List.take_append, List.take_append, size, rest a b ha hb]
      · intro same
        obtain ⟨xs, hx⟩ := g.arrange_nonempty
        obtain ⟨zs, hz⟩ := arrange_nonempty gs
        constructor
        · rw [← (Bag.arrange_apply ..).mp hx]
          apply (uniform_iff xs).mpr
          intro x h y k
          have starts (a : α) (ha : a ∈ xs) :
              arrange (g :: gs) ((a :: xs.erase a) ++ zs) :=
            ⟨_, (Bag.ofList_eq_iff.mpr (List.perm_cons_erase ha).symm).trans
              ((Bag.arrange_apply ..).mp hx), _, hz, rfl⟩
          exact (List.cons.inj (same _ _ (starts x h) (starts y k))).1
        · intro a b ha hb
          have eq := same (xs ++ a) (xs ++ b) ⟨_, hx, _, ha, rfl⟩ ⟨_, hx, _, hb, rfl⟩
          have size : xs.length = g.card := congrArg Bag.card (Bag.arrange_apply .. |>.mp hx)
          rw [List.take_append, List.take_append, size] at eq
          exact List.append_cancel_left eq

/-- For every ranking, testing its prefix at the full row count succeeds
exactly when it permits one list.
Proof sketch: every arrangement has the full row count, so taking that
prefix keeps the list. An arrangement always exists. -/
theorem uniqueRows_iff (r : Ranked α) : r.uniqueRows = true ↔ ND.Certain r.arrange := by
  rw [uniqueRows, uniquePrefix_iff, ND.certain_iff]
  constructor
  · intro agree
    obtain ⟨xs, hx⟩ := r.arrange_nonempty
    refine ⟨xs, hx, fun ys hy => ?_⟩
    have same := agree ys xs hy hx
    rwa [card_toBag_of_arrange hy, List.take_length,
      ← card_toBag_of_arrange hy, card_toBag_of_arrange hx, List.take_length] at same
  · rintro ⟨xs, _, fixed⟩ a b ha hb
    rw [fixed a ha, fixed b hb]

/-- Every ranking with at most one row permits exactly one list.
Proof sketch: all arrangements are permutations of one another. A permutation
of the empty list or a singleton leaves that list unchanged. -/
theorem uniqueRows_of_card_le_one {r : Ranked α} (size : r.toBag.card ≤ 1) :
    r.uniqueRows = true := by
  rw [uniqueRows_iff, ND.certain_iff]
  obtain ⟨xs, hx⟩ := r.arrange_nonempty
  refine ⟨xs, hx, fun ys hy => ?_⟩
  have perm := Bag.ofList_eq_iff.mp
    (((Bag.arrange_apply ..).mp (arrange_toBag hy)).trans
      ((Bag.arrange_apply ..).mp (arrange_toBag hx)).symm)
  rw [card_toBag_of_arrange hx] at size
  match xs with
  | [] => exact List.Perm.eq_nil perm
  | [_] => exact List.perm_singleton.mp perm
  | _ :: _ :: _ => simp at size

end Belay.Sqlite.Model.Bags.Ranked
