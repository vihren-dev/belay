module

public import Belay.Sqlite.Model.Execution.Dispatch.ProbeInstallLaws
import Belay.Sqlite.Model.Catalog
import all Belay.Sqlite.Model.Execution.Dispatch.AvoidsLaws
import all Belay.Sqlite.Model.Execution.Dispatch.RowComponentLaws
import all Belay.Sqlite.Model.Execution.Dispatch.RowComponents

public section

set_option doc.verso true

/-! Recover the rows installed by a single change, including the case
where an empty lookup comes from an absent physical row slot. -/

namespace Belay.Sqlite.Model
open LayoutAssignment

/-- For every patch with distinct physical addresses and every change
in it, {name}`LayoutAssignment.lookup` at that image and any name with
the same fold returns the change's new rows. Duplicated addresses,
unlisted changes and different folds impose no condition.

Proof sketch: use {name}`LayoutAssignment.lookup_perm` to move the chosen
change to the front. Its address then matches the first comparison. -/
theorem LayoutAssignment.lookup_at {patch : LayoutAssignment} {x : LayoutChange}
    (nd : (patch.map (·.location.address)).Nodup) (member : x ∈ patch)
    (name : Identifier) (same : name.folded = x.location.name.folded) :
    lookup patch x.location.image name = some x.after := by
  rw [lookup_perm (List.perm_cons_erase member) nd]
  simp [lookup, RowLocation.matchesTable, RowLocation.address, same]

/-- For any system, location and replacement lookup, assume the
location currently reads the given prior rows and the lookup supplies
the new rows at every spelling of the same folded name in that image.
Assume further that empty prior rows imply empty new rows. Then
{Lean.Doc.name}`RowLocation.read` after {Lean.Doc.name}`LayoutAssignment.install` returns the
new rows. There is no claim if any premise fails.

Proof sketch: transfer the selected database and recover the table
position and name from the catalog. At a stored position the indexed
map applies the replacement. When storage ends before that position,
both lookups yield empty rows and the last premise supplies the result. -/
theorem RowLocation.read_install (s : SqliteSystem) (loc : RowLocation)
    {before after : List Row} (f : Lookup) (present : loc.read s = some before)
    (change : ∀ name : Identifier, name.folded = loc.name.folded → f loc.image name = some after)
    (empty : before = [] → after = []) :
    loc.read (install f s) = some after := by
  let readTable := fun db : Database => do
    let (pos, _) ← db.catalog.findTable loc.name
    return (← db.table pos).rows
  have read_eq (t : SqliteSystem) : loc.read t = (loc.image.fetch t).bind readTable := by
    unfold RowLocation.read RowImage.fetch
    cases loc.image <;> simp [readTable, Option.bind_assoc]
  rw [read_eq] at present ⊢
  rw [RowImage.fetch_install]
  cases fetch : loc.image.fetch s with
  | none => simp [fetch] at present
  | some db =>
    cases found : db.catalog.findTable loc.name with
    | none => simp [fetch, readTable, found] at present
    | some hit =>
      rcases hit with ⟨pos, shape⟩
      obtain ⟨obj, atPos, objTable, name⟩ := Catalog.findTable_some _ _ _ _ found
      have table : db.catalog.tableAt pos = some shape := by
        cases obj; simp only at objTable; simp [Catalog.tableAt_eq, atPos, objTable]
      simp [fetch, readTable, found, Database.table_eq, table, List.getD_eq_getElem?_getD] at present
      simp only [Option.bind_eq_bind, Option.map_some, Option.bind_some, readTable, database, found, Database.table_eq,
        table, List.getD_eq_getElem?_getD, List.getElem?_mapIdx, atPos, change _ name]
      cases rows : db.rows[pos]? with
      | none =>
        have same := empty (by simpa [rows] using present.symm)
        rw [same]
        rfl
      | some => simp

/-- For every successful {name}`LayoutAssignment.rebuild` and every
listed change, assume that if the prior rows are empty then the new
rows are empty too. Reading that location in the result returns exactly
the new rows. Failed reconstruction, unlisted locations and changes
from empty to nonempty have no guarantee here.

Proof sketch: successful reconstruction checks the prior rows and
distinctness of the addresses. If all rows are unchanged, the original
read suffices. Otherwise combine {name}`LayoutAssignment.lookup_at` and
{name}`RowLocation.read_install`. -/
theorem LayoutAssignment.read_rebuild {patch : LayoutAssignment} {s t : SqliteSystem}
    (ok : rebuild patch s = some t) {x : LayoutChange} (member : x ∈ patch)
    (empty : x.before = [] → x.after = []) : x.location.read t = some x.after := by
  unfold rebuild at ok
  split at ok
  · rename_i checks
    have present := beq_iff_eq.mp (List.all_eq_true.mp checks.2 x member)
    split at ok
    · rename_i unchanged
      cases ok
      rw [present, beq_iff_eq.mp (List.all_eq_true.mp unchanged x member)]
    · cases ok
      exact RowLocation.read_install s x.location (lookup patch) present (lookup_at checks.1 member) empty
  · contradiction

namespace RowGroup

variable {g : RowGroup} {s : SqliteSystem} {k budget count : Nat}
  {results : List (SqliteSystem × RowGroup)} {next : SqliteSystem × RowGroup}

/-- For every group with valid assignment and any target assignment
whose witness entries the group realizes, suppose rebuilding the patch
from {name}`patchTo` succeeds. Each listed location in the resulting
system reads the entire target witness. There is no claim for other
locations, failed reconstruction or missing validity or realization.

Proof sketch: both witnesses have keys that permute the original key
list. Equal lengths imply an empty prior table remains empty. Apply
{name}`LayoutAssignment.read_rebuild` to each mapped location. -/
theorem patchTo_read {pinned : RowAssignment} {t : SqliteSystem} {loc : RowLocation}
    (valid : g.assignment.Valid)
    (real : g.assignment.Realizes (pinned.witness.map fun row => (row.rowid.toNat, row.values)))
    (built : (g.patchTo pinned).rebuild s = some t) (hit : loc ∈ g.locations) :
    loc.read t = some pinned.witness := by
  have lengths : pinned.witness.length = g.assignment.witness.length := by
    have prior := (RowAssignment.witness_realizes valid).keys_perm
    simpa using (real.keys_perm.trans prior.symm).length_eq
  have change : ⟨loc, g.assignment.witness, pinned.witness⟩ ∈ g.patchTo pinned :=
    List.mem_map_of_mem hit
  apply LayoutAssignment.read_rebuild built change
  change g.assignment.witness = [] → pinned.witness = []
  intro empty
  exact List.length_eq_zero_iff.mp (lengths.trans (by rw [empty]; rfl))

/-- For any single permutation component satisfying
{name}`LayoutAssignment.WellFormed` on a system, and any key and budget,
suppose {name}`countProbes` returns results. For every listed pair, the
returned group as a single permutation component satisfies
{name}`LayoutAssignment.WellFormed` on the returned system. Refusal,
empty listings and an invalid initial candidate impose no condition.

Proof sketch: the original sample rebuilds the input system. Use
{name}`countProbes_install` to identify the resulting system and
{name}`countProbes_member` to preserve validity and the location list.
The sample keeps distinct addresses. Apply {name}`patchTo_read` to
recover its expected rows in every image. -/
theorem countProbes_wellFormed (wf : WellFormed [.permutation g] s)
    (ok : g.countProbes s k budget = (count, some results)) (mem : next ∈ results) :
    WellFormed [.permutation next.2] next.1 := by
  obtain ⟨good, a, chosen, unique, rows⟩ := wf
  obtain ⟨valid, nonempty⟩ := good (.permutation g) List.mem_cons_self
  have eq : a = g.patchTo g.assignment := by
    simp [LayoutAssignment.sample, SqliteComponent.sample] at chosen
    exact chosen.symm
  subst a
  have sample : (g.patchTo g.assignment).rebuild s = some s := by
    have old := List.all_eq_true.mpr (fun x mem => beq_iff_eq.mpr (rows x mem).1)
    have unchanged := List.all_eq_true.mpr (fun x mem => beq_iff_eq.mpr (rows x mem).2)
    simp only [LayoutAssignment.rebuild, old, unchanged, unique, and_self, ↓reduceIte]
  obtain ⟨other, locs, _⟩ := countProbes_member valid ok mem
  have built := (countProbes_install valid ok mem sample).2
  refine ⟨?_, next.2.patchTo next.2.assignment, ?_, ?_, ?_⟩
  · intro c member
    obtain rfl := List.mem_singleton.mp member
    exact ⟨other, locs ▸ nonempty⟩
  · simp [LayoutAssignment.sample, SqliteComponent.sample, layout, patchTo]
  · simpa only [patchTo, List.map_map, Function.comp_def, locs] using unique
  · intro x member
    obtain ⟨loc, hit, rfl⟩ := List.mem_map.mp member
    rw [locs] at hit
    refine ⟨?_, rfl⟩
    exact patchTo_read valid (countProbes_witness valid ok mem).1 built hit

end RowGroup
end Belay.Sqlite.Model
