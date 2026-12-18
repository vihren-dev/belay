module

public import Belay.Sqlite.Model.Mutation.ForeignKeys.RowAgreementLaws
import all Belay.Sqlite.Model.Mutation.ForeignKeys.RowAgreementLaws
import Belay.Sqlite.Model.Catalog.MappingCoverageLaws
public import Belay.Sqlite.Model.Resolution.Write.ForeignKeyPlan
import Belay.Sqlite.Model.Resolution.Write.ForeignKeyPlanLaws

public section

set_option doc.verso true

/-! The child cells preserved when UPDATE skips a foreign key. -/

namespace Belay.Sqlite.Model

/-- For every catalog-selected link and two rows, an unchanged declaration and equal
unmarked cells imply equal selected child cells. Missing or mismatched parents use the
declaration fallback. Proof sketch: every selected position belongs to the declaration. -/
theorem ForeignKeyLink.childAgrees_of_unchanged {catalog : Catalog} {link : ForeignKeyLink} {old new : Row}
    {changed : List Nat} (choice : link.parent = catalog.parentLink link.key)
    (unchanged : link.key.childChanged changed = false)
    (coverage : ∀ position ∉ changed, old.values.getD position .null = new.values.getD position .null) :
    link.ChildAgrees old new := by
  intro position member
  apply coverage
  have declared : position ∈ link.key.columns := by
    cases parent : link.parent with
    | missing | mismatch other => simpa [parent] using member
    | located other key => exact Catalog.parentLink_child_mem choice parent (by simpa [parent] using member)
  exact ForeignKey.child_unchanged unchanged declared

end Belay.Sqlite.Model
