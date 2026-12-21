module

public import Belay.Sqlite.Model.Resolution.Write.ForeignKeyPlan
import all Belay.Sqlite.Model.Resolution.Write.ForeignKeyPlan
import Belay.Sqlite.Model.Catalog.AddColumnReadLaws
import Belay.Sqlite.Model.Catalog.CatalogStepLaws
import Belay.Sqlite.Model.Values.Core.IdentifierLaws

public section

set_option doc.verso true

/-! The self-reference and level tests used to select foreign keys for UPDATE. -/

namespace Belay.Sqlite.Model

/-- For every table object and catalog-selected link located at that object, its
declaration references the object name. Proof sketch: the selected table lookup gives
folded-name equality. The link need not itself be a child of that table. -/
theorem Catalog.parentLink_selfReferences {catalog : Catalog} {link : ForeignKeyLink} {position : Nat}
    {name : Identifier} {table : CatalogTable} {key : ParentKey}
    (atTarget : catalog[position]? = some { name, entry := .table table })
    (choice : link.parent = catalog.parentLink link.key) (located : link.parent = .located position key) :
    link.key.selfReferences name = true := by
  rw [choice] at located
  obtain ⟨parent, found, _⟩ := Catalog.parentLink_located located
  obtain ⟨object, atObject, _, sameName⟩ := Catalog.findTable_some catalog link.key.table position parent found
  rw [atTarget, Option.some.injEq] at atObject
  subst object
  simpa only [ForeignKey.selfReferences, Identifier.sameName_eq, beq_iff_eq] using sameName.symm

/-- For every link list and UPDATE classified at level zero, all child-change checks
and all parent-change checks are false. Proof sketch: the level-zero branch requires
both filtered lists to be empty. -/
theorem updateLevel_zero_checks {links : List ForeignKeyLink} {position : Nat} {name : Identifier}
    {table : CatalogTable} {changed : List Nat} (zero : updateLevel links position name table changed = 0) :
    (∀ link ∈ childLinks links position, link.key.childChanged changed = false) ∧
    (∀ link ∈ parentLinks links position, link.key.parentChanged table changed = false) := by
  unfold updateLevel at zero
  extract_lets children parents at zero
  split at zero
  · cases zero
  · split at zero
    · rename_i empty
      have childEmpty : children = [] := List.isEmpty_iff.mp (Bool.and_eq_true_iff.mp empty).1
      have parentEmpty : parents = [] := List.isEmpty_iff.mp (Bool.and_eq_true_iff.mp empty).2
      constructor
      · simpa only [children, List.filter_eq_nil_iff, Bool.not_eq_true] using childEmpty
      · simpa only [parents, List.filter_eq_nil_iff, Bool.not_eq_true] using parentEmpty
    · cases zero

end Belay.Sqlite.Model
