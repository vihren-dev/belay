module

public import Belay.Sqlite.Model.Execution.Dispatch.RowWitness
public import Belay.Sqlite.Model.Execution.Dispatch.MaterializeLaws
public import Belay.Sqlite.Model.Bags.PointLaws
public import Belay.Sqlite.Model.Bags.Ranked

public section

set_option doc.verso true

/-! A concrete fallback must respect every earlier observation. -/

namespace Belay.Sqlite.Model.RowAssignment

/-- For every valid row assignment, the natural rowids and values from
{name}`witness` satisfy {name}`Bags.Assignment.Realizes` for that assignment.
Proof sketch: converting a natural rowid to an integer and back preserves it.
Sorting permutes the entries from the valid sample. -/
theorem witness_realizes {s : RowAssignment} (valid : s.Valid) :
    s.Realizes (s.witness.map fun row => (row.rowid.toNat, row.values)) := by
  apply valid.sample.perm
  simp [witness, Function.comp_def]
  exact List.mergeSort_perm _ _

/-- For any assignment, including one without a validity proof,
{name}`witness` orders the rows by nondecreasing rowid.
Proof sketch: integer conversion preserves the order used by merge sort. -/
theorem witness_ordered (s : RowAssignment) :
    s.witness.Pairwise (fun a b => a.rowid ≤ b.rowid) := by
  unfold witness
  rw [List.pairwise_map]
  apply (List.pairwise_mergeSort (le := fun (a b : Nat × List Value) => a.1 <= b.1)
    (by intros; simp_all; omega) (by intros; simp; omega) s.sample).imp
  intro a b h
  simpa using h

/-- For every valid group and every list of physical entries,
{name}`Bags.Assignment.Realizes` holds exactly when that list permutes
the keys and values of a witness built from one of the distinct pool
orders in {name}`Bags.permutationsOf`. The pins are the same in every
order. Proof sketch: use the characterization by zipping slots with
permutations. Sorting a witness leaves that pairing intact. -/
theorem listing_iff (s : RowAssignment) (valid : s.Valid) (entries : List (Nat × List Value)) :
    s.Realizes entries ↔ ∃ values, values ∈ (Bags.permutationsOf s.pool).eraseDups ∧
      entries.Perm ((witness { s with pool := values }).map fun r => (r.rowid.toNat, r.values)) := by
  rw [valid.realizes_iff]
  apply exists_congr
  intro values
  rw [List.mem_eraseDups, Bags.mem_permutationsOf]
  apply and_congr_right
  intro _
  simp [witness, Function.comp_def]
  have sorted := List.mergeSort_perm ({ s with pool := values } : RowAssignment).sample
    (fun a b => a.1 <= b.1)
  exact ⟨fun h => h.trans sorted.symm, fun h => h.trans sorted⟩

/-- For all column definitions, conversion flags and source rows, if the
entries from a witness satisfy the fresh assignment for that copy, the
witness has exactly the entries of {name}`materializedRows` for some
permutation of the source. This includes witnesses after a point read
when the restriction preserved membership in the original group.
Proof sketch: {name}`materialized_assignment_iff` supplies the order up to
permutation of the resulting entries. Both lists have strictly increasing
keys, so they agree entry by entry. -/
theorem witness_copy (s : RowAssignment) (columns : List CatalogColumn)
    (flex : List Bool) (rows : List (List Value))
    (ok : (Bags.Assignment.fresh 1 (rows.map (materializedValues columns flex))).Realizes
      (s.witness.map fun r => (r.rowid.toNat, r.values))) :
    ∃ order, List.Perm order rows ∧
      (s.witness.map fun r => (r.rowid.toNat, r.values)) =
      ((materializedRows columns flex order).map fun r => (r.rowid.toNat, r.values)) := by
  obtain ⟨order, perm, entries⟩ := (materialized_assignment_iff _ _ _ _).mp ok
  refine ⟨order, perm, entries.eq_of_pairwise (le := fun a b => a.1 < b.1) ?_ ?_ ?_⟩
  · intro a b _ _ h g
    exact False.elim (Nat.lt_asymm h g)
  · have unique := (Bags.Assignment.valid_fresh _ _).distinct ok
    rw [List.Nodup, List.pairwise_map, List.pairwise_map] at unique
    rw [List.pairwise_map]
    exact ((witness_ordered s).and unique).imp fun {a b} h =>
      Nat.lt_of_le_of_ne (Int.toNat_le_toNat h.1) h.2
  · rw [materialized_entries]
    apply (List.pairwise_map (R := fun a b : Nat => a < b) (f := Prod.fst)).mp
    rw [List.map_fst_zip (by simp)]
    exact List.pairwise_lt_range'

end Belay.Sqlite.Model.RowAssignment
