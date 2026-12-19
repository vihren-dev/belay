module

public import Belay.Sqlite.Model.Mutation.Ddl.CatalogOutline
import all Belay.Sqlite.Model.Mutation.Ddl.CatalogOutline
import Belay.Sqlite.Model.Catalog.StoredCellLaws

public section

set_option doc.verso true

namespace Belay.Sqlite.Model

/-- For any two catalogs with one outline, the catalogs have the same length. Proof sketch: the
lengths of the outlines are the lengths of the catalogs. -/
theorem Catalog.length_of_outline {old new : Catalog} (same : new.outline = old.outline) :
    new.length = old.length := by
  simpa [Catalog.outline] using congrArg List.length same

/-- For any two catalogs with one outline and every position: the table of the new catalog at the
position is absent exactly when that of the old catalog is, and else has the same shape after
{name}`CatalogTable.blankNames`. Proof sketch: the outline at the position is the same, and a case
on the entry of each catalog at the position. -/
theorem Catalog.tableAt_of_outline {old new : Catalog} (same : new.outline = old.outline) (position : Nat) :
    (new.tableAt position).map CatalogTable.blankNames = (old.tableAt position).map CatalogTable.blankNames := by
  have at_position := congrArg (·[position]?) same
  simp only [Catalog.outline, List.getElem?_map] at at_position
  rw [Catalog.tableAt_eq, Catalog.tableAt_eq]
  cases hn : new[position]? with
  | none => cases ho : old[position]? with
    | none => rfl
    | some object => simp [hn, ho] at at_position
  | some newObject => cases ho : old[position]? with
    | none => simp [hn, ho] at at_position
    | some oldObject =>
      rcases newObject with ⟨_, newEntry⟩
      rcases oldObject with ⟨_, oldEntry⟩
      simp only [hn, ho, Option.map_some, Option.some.injEq] at at_position
      cases newEntry <;> cases oldEntry <;> simp_all [CatalogEntry.outline, CatalogOutline.table.injEq]

/-- For any two catalogs that pass {name}`Catalog.sameOutline`: the outlines are equal. Proof sketch: the test is an
equality test. -/
theorem Catalog.sameOutline_eq {old new : Catalog} (same : old.sameOutline new = true) :
    new.outline = old.outline := by
  simpa [Catalog.sameOutline] using same

/-- For any two catalogs that pass {name}`Catalog.keepsOutline`: the outlines are equal and the
selected parents are equal. Proof sketch: both tests of the conjunction are equality tests. -/
theorem Catalog.keepsOutline_eq {old new : Catalog} (kept : old.keepsOutline new = true) :
    new.outline = old.outline ∧ new.selectedParents = old.selectedParents := by
  simpa [Catalog.keepsOutline] using kept

end Belay.Sqlite.Model
