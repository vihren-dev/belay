module

public import Belay.Sqlite.Model.Execution.Dispatch.PublishLayoutLaws
import all Belay.Sqlite.Model.Execution.Dispatch.DelayedCopy
import all Belay.Sqlite.Model.Execution.Dispatch.PublishLayoutLaws
import all Belay.Sqlite.Model.Execution.Dispatch.RowComponents
import all Belay.Sqlite.Model.Execution.State.System

public section

set_option doc.verso true

/-! A single CTAS assignment updates every copy of the committed table. -/

namespace Belay.Sqlite.Model
open LayoutAssignment

/-- All entries of a shared copy have identical before and after rows.
A lookup at any listed image therefore changes exactly the chosen name,
including its alternate spellings. -/
private theorem repeated (images : List RowLocation) (name : Identifier)
    (same : ∀ loc ∈ images, loc.name = name)
    (before after : List Row) (i : RowImage) (hit : ⟨i, name⟩ ∈ images) :
    lookup (images.map fun loc => ⟨loc, before, after⟩) i =
      fun n => if n.folded = name.folded then some after else none := by
  funext n
  unfold lookup
  by_cases eq : n.folded = name.folded
  · have yes : ((images.map fun loc => LayoutChange.mk loc before after).find?
        (fun x => x.location.matchesTable i n)).isSome := by
      rw [List.find?_isSome]
      exact ⟨⟨⟨i, name⟩, before, after⟩, List.mem_map_of_mem hit, by simp [RowLocation.matchesTable, RowLocation.address, eq]⟩
    obtain ⟨x, found⟩ := Option.isSome_iff_exists.mp yes
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp (List.mem_of_find?_eq_some found)
    simp [found, eq]
  · have miss : ((images.map fun loc => LayoutChange.mk loc before after).find?
        (fun x => x.location.matchesTable i n)) = none := by
      apply List.find?_eq_none.mpr
      intro x mem
      obtain ⟨loc, listed, rfl⟩ := List.mem_map.mp mem
      simp [RowLocation.matchesTable, RowLocation.address, same loc listed, Ne.symm eq]
    simp [miss, eq]

/-- For every system, ID, handle and MAIN file with no transaction
snapshot on that handle, for every table name, pair of assignments
and incoming database, the joint patch on {name}`SqliteSystem.copyLocations`
gives the acting MAIN the same rows as the file and satisfies
{name}`LayoutAssignment.Mirrors`. No guarantee follows for a private
transaction or a different backing file. Proof sketch: each eligible
peer contributes its live and, when needed, saved MAIN. Every listed
location has the same name and replacement. -/
theorem SqliteSystem.copyLocations_mirror (s : SqliteSystem) (id : Int)
    (h : SqliteHandle) (file : String) (name : Identifier)
    (owner : h.file = some file) (idle : h.session.state.snapshot = none)
    (a b : RowAssignment) (db : Database) :
    let g : RowGroup := ⟨a, s.copyLocations id h .main name⟩
    let f := lookup (g.patchTo b)
    database f (.live id .main) db = database f (.file file) db ∧ Mirrors f s id file db := by
  let locs := s.copyLocations id h .main name
  let f := lookup ((RowGroup.mk a locs).patchTo b)
  have names : ∀ loc ∈ locs, loc.name = name := by
    intro loc mem
    simp [locs, copyLocations, owner, idle] at mem
    rcases mem with rfl | rfl | ⟨i, peer, _, hit⟩
    · rfl
    · rfl
    obtain ⟨_, rest⟩ := hit
    split at rest
    · simp at rest; rcases rest with rfl | rfl <;> rfl
    · simp at rest; subst loc; rfl
  have same (i : RowImage) (hit : ⟨i, name⟩ ∈ locs) :
      database f i db = database f (.file file) db := by
    have fileHit : ⟨RowImage.file file, name⟩ ∈ locs := by simp [locs, copyLocations, owner, idle]
    unfold database
    rw [show f i = f (.file file) from
      (repeated locs name names _ _ i hit).trans (repeated locs name names _ _ _ fileHit).symm]
  refine ⟨same _ (by simp [locs, copyLocations, owner, idle]), ?_⟩
  intro i peer mem different opened free
  constructor
  · apply same
    simp [locs, copyLocations, owner, idle]
    right
    exact ⟨i, peer, mem, by simp [different, opened, free]; split <;> simp⟩
  · intro saved
    apply same
    simp [locs, copyLocations, owner, idle]
    exact ⟨i, peer, mem, by simp [different, opened, free, saved]⟩

end Belay.Sqlite.Model
