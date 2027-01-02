import BelaySqlite.ReadPage
import BelaySqlite.ReadOrderLaws

set_option doc.verso true

/-! Offsetting into a tie changes which rows the sample should choose.
Rotating that tie affects neither the set of arrangements nor multiplicity. -/

namespace BelaySqlite.Read
open Belay.Sqlite.Model BelayFoundations.Exec

variable {α : Type}

/-- Concatenate a prefix of each group. Its length is the number of
positions from that group inside the requested page. Supply groups in
canonical order to sample their least rows. -/
def pageRows : List (List α) → Nat → Nat → List α
  | [], _, _ => []
  | g :: gs, skip, keep =>
    let n := min (g.length - skip) keep
    g.take n ++ pageRows gs (skip - g.length) (keep - n)

/-- At zero offset no tie needs rotation. Proof sketch: inspect the input. -/
private theorem align_zero (groups : List (List α)) : alignPage groups 0 = groups := by
  cases groups <;> simp [alignPage]

/-- Every group before and after the first cut is unchanged. At the cut
the suffix moves to the front. Proof sketch: for an offset outside the
group the rotation is the identity. At a cut the remaining offset is zero. -/
private theorem align_cons (g : List α) (gs : List (List α)) (skip : Nat) :
    alignPage (g :: gs) skip =
      (g.drop (g.length - skip) ++ g.take (g.length - skip)) :: alignPage gs (skip - g.length) := by
  rw [alignPage]
  split
  · subst skip
    simp [align_zero]
  · split
    · next h => simp [Nat.sub_eq_zero_of_le h]
    · next h => simp [Nat.sub_eq_zero_of_le (Nat.le_of_not_ge h), align_zero]

/-- For every offset, the aligned groups permit exactly the original
arrangements. Proof sketch: induct on the groups. Swapping the two parts
of a tie preserves that group's permutation class. -/
theorem arranged_alignPage (groups : List (List α)) (skip : Nat) (xs : List α) :
    Arranged (alignPage groups skip) xs ↔ Arranged groups xs := by
  induction groups generalizing skip xs with
  | nil => rfl
  | cons g gs ih =>
    have rot : (g.drop (g.length - skip) ++ g.take (g.length - skip)).Perm g := by
      exact List.perm_append_comm.trans (by rw [List.take_append_drop])
    simp only [align_cons, Arranged, rot.congr_right, ih]

/-- Dropping the offset after rotating a group leaves its original prefix
of the remaining length. Proof sketch: the rotated suffix is discarded
in full, including when the offset reaches or passes the group end. -/
private theorem drop_rotated (g : List α) (skip : Nat) :
    (g.drop (g.length - skip) ++ g.take (g.length - skip)).drop skip = g.take (g.length - skip) := by
  by_cases h : skip ≤ g.length
  · have eq : (g.drop (g.length - skip)).length = skip := by simp; omega
    simpa only [eq] using List.drop_left (l₁ := g.drop (g.length - skip)) (l₂ := g.take (g.length - skip))
  · simp [Nat.sub_eq_zero_of_le (Nat.le_of_not_ge h), List.drop_eq_nil_of_le (Nat.le_of_not_ge h)]

/-- For any offset and limit the page of the flattened aligned groups
contains the required prefix of each input group. Proof sketch: distribute
drop and take across each group boundary. Rotation leaves the length intact.
After dropping, the retained group is the prefix from {name}`drop_rotated`. -/
theorem flatten_alignPage (groups : List (List α)) (skip keep : Nat) :
    (((alignPage groups skip).flatten).drop skip).take keep = pageRows groups skip keep := by
  induction groups generalizing skip keep with
  | nil => simp [alignPage, pageRows]
  | cons g gs ih =>
    have len : (g.drop (g.length - skip) ++ g.take (g.length - skip)).length = g.length := by
      rw [List.length_append, Nat.add_comm, ← List.length_append, List.take_append_drop]
    rw [align_cons, List.flatten_cons, List.drop_append, len, drop_rotated,
      List.take_append, List.take_take, List.length_take, ih, pageRows]
    rw [Nat.min_comm keep, Nat.min_eq_left (Nat.sub_le _ _)]
    congr 2
    omega

/-- At every public world, for every offset and limit the program delivers
exactly the slices of permitted arrangements. No gap is possible.
Proof sketch: use the arrangement continuation law and erase the alignment
by {name}`arranged_alignPage`. -/
theorem allowed_page (key : Decision) (groups : List (List (List Value))) (skip keep : Nat)
    (u : World Public) (e : End (List (List Value))) :
    allowed (page key groups skip keep) u e ↔
      ∃ xs, Arranged groups xs ∧ e = .value ((xs.drop skip).take keep) := by
  rw [page, allowed_arrangeThen]
  simp only [arranged_alignPage]
  exact exists_congr fun _ => and_congr_right fun _ => eq_comm

/-- At every public world, for every offset and limit zero replay returns
the first rows of each group up to its retained count. Proof sketch: use
the stable replay law followed by {name}`flatten_alignPage`. -/
theorem replay_page (key : Decision) (groups : List (List (List Value))) (skip keep : Nat)
    (u : World Public) :
    replay (world u (fun _ => 0)) (page key groups skip keep) = .value (pageRows groups skip keep) := by
  rw [page, replay_arrangeThen, flatten_alignPage]
  rfl

end BelaySqlite.Read
