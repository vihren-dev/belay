module

public import Belay.Sqlite.Model.Execution.Dispatch.RowComponents
import all Belay.Sqlite.Model.Execution.Dispatch.RowComponents
import Belay.Sqlite.Model.Catalog

public section

set_option doc.verso true

/-! Installing a joint patch respects first-match priority. The laws
below are about installation after choosing a patch. Prior-row checks
belong to reconstruction and remain separate. -/

namespace Belay.Sqlite.Model.LayoutAssignment

/-- For every pair of lookups, image and database, applying {name}`database`
twice equals one application that prefers the second update and falls
back to the first wherever the second gives no rows. Missing catalog
positions preserve the stored rows.
Proof sketch: compose both indexed maps and inspect the shared catalog
position and the later lookup. -/
theorem database_database (f g : Lookup) (image : RowImage) (db : Database) :
    database f image (database g image db) =
      database (fun i n => (f i n).or (g i n)) image db := by
  simp only [database, List.mapIdx_mapIdx, Function.comp_def]
  congr 2
  funext i rows
  cases db.catalog[i]? with
  | none => rfl
  | some obj =>
    dsimp only
    cases f image obj.name <;> rfl

/-- For every pair of lookups, image selector and family of databases,
applying {name}`schemas` twice equals applying the combined lookup once,
preferring the later result at each slot. This includes attachments.
Proof sketch: compose the two slot maps and use {name}`database_database`. -/
theorem schemas_schemas (f g : Lookup) (image : SchemaId → RowImage) (db : Schemas Database) :
    schemas f image (schemas g image db) =
      schemas (fun i n => (f i n).or (g i n)) image db := by
  simp only [schemas, Schemas.mapWithId_mapWithId, database_database]

/-- For every system and two lookups, applying {name}`install` first
with the second argument and then with the first equals installing once
with the first lookup taking priority. An absent result falls back to
the second lookup, and two absent results preserve the original rows.
This equality covers complete systems, including files, live databases
and saved snapshots. It requires no uniqueness assumptions.

Proof sketch: compose the two maps on files and handles. Use
{name}`database_database` on files and {name}`schemas_schemas` on the
live and optional saved images. -/
theorem install_install (f g : Lookup) (s : SqliteSystem) :
    install f (install g s) = install (fun i n => (f i n).or (g i n)) s := by
  simp only [install, List.map_map, Option.map_map, Function.comp_def, database_database, schemas_schemas]

/-- For any two patches, {name}`lookup` on their concatenation chooses
the first patch's result when present and otherwise the second's result.
This includes overlapping addresses and empty patches.
Proof sketch: the first match in an append is the first available match
in the two lists. -/
theorem lookup_append (xs ys : LayoutAssignment) :
    lookup (xs ++ ys) = fun i n => (lookup xs i n).or (lookup ys i n) := by
  funext i n
  simp only [lookup, List.find?_append, Option.map_or]

/-- For every pair of patches and system, installing the lookup of
their concatenation equals installing the right patch and then the left
one. Earlier entries have priority even on overlapping addresses.
Proof sketch: combine {name}`lookup_append` with {name}`install_install`. -/
theorem install_append (xs ys : LayoutAssignment) (s : SqliteSystem) :
    install (lookup (xs ++ ys)) s = install (lookup xs) (install (lookup ys) s) := by
  rw [lookup_append, install_install]

/-- For every pair of patches, if each physical address in the second
also occurs in the first, appending the second leaves {name}`lookup`
unchanged. No claim follows for uncovered addresses.

Proof sketch: a hit on the first patch wins. When it misses, a hit in the
second would contradict coverage because matching uses the address. -/
theorem lookup_override (xs ys : LayoutAssignment)
    (covers : ∀ y ∈ ys, ∃ x ∈ xs, x.location.address = y.location.address) :
    lookup (xs ++ ys) = lookup xs := by
  funext i n
  rw [lookup_append]
  simp only [lookup]
  cases hx : xs.find? (fun x => x.location.matchesTable i n) with
  | some => rfl
  | none =>
    have hy : ys.find? (fun y => y.location.matchesTable i n) = none := by
      apply List.find?_eq_none.mpr
      intro y mem
      obtain ⟨x, hit, eq⟩ := covers y mem
      have miss := List.find?_eq_none.mp hx x hit
      simpa only [RowLocation.matchesTable, eq] using miss
    rw [hy]
    rfl

/-- For every system and two patches, suppose every physical address in
the second also occurs in the first. Installing the second followed by
the first then yields exactly the system obtained by installing only
the first. Without coverage there is no conclusion.
Proof sketch: rewrite the two installations as one concatenation and use
{name}`lookup_override`. -/
theorem install_override (xs ys : LayoutAssignment) (s : SqliteSystem)
    (covers : ∀ y ∈ ys, ∃ x ∈ xs, x.location.address = y.location.address) :
    install (lookup xs) (install (lookup ys) s) = install (lookup xs) s := by
  rw [← install_append, lookup_override xs ys covers]

end Belay.Sqlite.Model.LayoutAssignment

namespace Belay.Sqlite.Model.RowGroup
open LayoutAssignment

/-- For every group, intermediate assignment and final assignment,
{name}`LayoutAssignment.lookup` of the patch to the final assignment
is independent of the intermediate assignment. The patch itself can
have different prior rows.
Proof sketch: the search checks only locations and returns final rows. -/
theorem lookup_patchTo (g : RowGroup) (pinned final : RowAssignment) :
    lookup (patchTo { g with assignment := pinned } final) = lookup (g.patchTo final) := by
  funext i n
  simp only [lookup, patchTo, List.find?_map, Function.comp_def, Option.map_map]

/-- For every group, intermediate assignment, final assignment and
system, installing a patch to the intermediate assignment followed by a
patch from it to the final assignment equals installing the direct patch.
This concerns {name}`LayoutAssignment.install` only. It imposes no
permission or prior-row checks.
Proof sketch: each patch covers every group location. Apply
{name}`install_override` and {name}`lookup_patchTo`. -/
theorem patchTo_override (g : RowGroup) (pinned final : RowAssignment) (s : SqliteSystem) :
    install (lookup (patchTo { g with assignment := pinned } final))
      (install (lookup (g.patchTo pinned)) s) = install (lookup (g.patchTo final)) s := by
  rw [install_override]
  · rw [lookup_patchTo]
  · intro y mem
    obtain ⟨loc, hit, rfl⟩ := List.mem_map.mp mem
    exact ⟨_, List.mem_map_of_mem hit, rfl⟩

/-- For every group, intermediate assignment, final assignment,
surrounding patches and system, first install the group patch to the
intermediate assignment. Then install a joint patch with that group's
final patch between the surrounding patches. This yields exactly the
system from installing the joint patch with the direct group patch
instead. Overlaps in the surrounding patches follow the usual lookup
priority. This equality does not establish reconstruction checks.

Proof sketch: the joint patch covers all addresses of the intermediate
patch. Discard the earlier installation with {name}`install_override`,
then use {name}`lookup_append` and {name}`lookup_patchTo`. -/
theorem patchTo_override_product (g : RowGroup) (pinned final : RowAssignment)
    (xs ys : LayoutAssignment) (s : SqliteSystem) :
    install (lookup (xs ++ patchTo { g with assignment := pinned } final ++ ys))
      (install (lookup (g.patchTo pinned)) s) =
      install (lookup (xs ++ g.patchTo final ++ ys)) s := by
  rw [install_override]
  · simp only [lookup_append, lookup_patchTo]
  · intro y mem
    obtain ⟨loc, hit, rfl⟩ := List.mem_map.mp mem
    exact ⟨_, List.mem_append_left _ (List.mem_append_right _ (List.mem_map_of_mem hit)), rfl⟩

end Belay.Sqlite.Model.RowGroup
