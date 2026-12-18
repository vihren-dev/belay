module

public import Belay.Sqlite.Model.Catalog.ParentKeyLookup
public import Belay.Sqlite.Model.Catalog.ParentKeys
import all Belay.Sqlite.Model.Catalog.ParentKeyLookup
import all Belay.Sqlite.Model.Catalog.ParentKeys

public section

set_option doc.verso true

/-! Which links the catalog selects at a child position. -/

namespace Belay.Sqlite.Model

/-- A link belongs to the catalog's child links at a position exactly when its child is that
position, its key is declared by that table, and its parent is the catalog's selection.
No link belongs at a position without a table. Proof sketch: unpack the catalog traversal,
then identify the position from its indexed entry. -/
theorem Catalog.mem_childLinks_iff (catalog : Catalog) (position : Nat) (link : ForeignKeyLink) :
    link ∈ childLinks catalog.foreignKeyLinks position ↔
      link.child = position ∧ link.parent = catalog.parentLink link.key ∧
        ∃ shape, catalog.tableAt position = some shape ∧ link.key ∈ shape.allForeignKeys := by
  simp only [childLinks, List.mem_reverse, List.mem_filter, beq_iff_eq]
  constructor
  · rintro ⟨member, child⟩
    obtain ⟨⟨object, place⟩, atPlace, member⟩ := List.mem_flatMap.mp member
    have entry := List.mem_zipIdx_iff_getElem?.mp atPlace
    rcases object with ⟨name, objectEntry⟩
    cases kind : objectEntry with
    | index _ | view _ => simp [kind] at member
    | trigger _ => simp [kind] at member
    | table shape =>
      simp only [kind, List.mem_map] at member
      obtain ⟨key, declared, same⟩ := member
      subst link
      simp only at child
      subst place
      exact ⟨rfl, rfl, shape, by simp [Catalog.tableAt, entry, kind], declared⟩
  · rintro ⟨child, parent, shape, atShape, declared⟩
    refine ⟨?_, child⟩
    unfold Catalog.tableAt at atShape
    cases entry : catalog[position]? with
    | none => simp [entry] at atShape
    | some object =>
      rcases object with ⟨name, objectEntry⟩
      cases kind : objectEntry with
      | index _ | view _ => simp [entry, kind] at atShape
      | trigger _ => simp [entry, kind] at atShape
      | table found =>
        have same : found = shape := by simpa [entry, kind] using atShape
        subst found
        apply List.mem_flatMap.mpr
        refine ⟨({ name, entry := .table shape }, position), List.mem_zipIdx_iff_getElem?.mpr (by simpa [kind] using entry), ?_⟩
        simp only [List.mem_map]
        refine ⟨link.key, declared, ?_⟩
        cases link
        simp_all

end Belay.Sqlite.Model
