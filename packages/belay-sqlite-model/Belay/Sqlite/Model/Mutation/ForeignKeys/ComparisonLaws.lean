module

import Belay.Sqlite.Model.Catalog.ChildPositionLaws
import Belay.Sqlite.Model.Catalog.StoredCellLaws
import Belay.Sqlite.Model.Expressions.InValueEqualsLaws
import Belay.Sqlite.Model.Query.Calm.ParentLookupLaws
import Belay.Sqlite.Model.Resolution.Select.ComparisonAffinityLaws
import Belay.Sqlite.Model.Values.Scalar.StoreValueLaws
import all Belay.Sqlite.Model.Mutation.ForeignKeys.Match
public import Belay.Sqlite.Model.Mutation.ForeignKeys.Match -- shake: keep (ADR 0036 D4)

public section

set_option doc.verso true

/-! Conditions under which a parent's child scan agrees with a child's parent lookup.
These conditions quantify over future stored rows as well as the rows of an input database.
They expose the comparison premise that enforcement alone does not provide. -/

namespace Belay.Sqlite.Model

/-- For the supplied link, table definitions and comparison key, every pair of stored rows
with no selected NULL child value gives the same Boolean result from {name}`childMatches`
and a lookup in the singleton parent row with {name}`parentFound`. Rows with a selected NULL
value impose nothing. The comparison key must separately be the key selected by the mapping.
This is a comparison property, not a claim that the parent row exists in a database. -/
def ForeignKeyLink.LookupScanConsistent (link : ForeignKeyLink) (child parent : CatalogTable)
    (key : ParentKey) : Prop :=
  ∀ parentRow childRow, parentRow.Stored parent.columns → childRow.Stored child.columns →
    link.hasNull childRow.values = false →
    childMatches child parent link key parentRow childRow =
      parentFound parent key link childRow.values [parentRow] none

/-- For a single selected column pair whose parent has BLOB affinity and whose child has
nonnumeric affinity, the scan and lookup agree for every stored row pair with no selected
NULL. The parent column's collation is unrestricted. The proof reduces both operations
to the same comparison without an affinity conversion. -/
theorem ForeignKeyLink.lookupScanConsistent_blob (link : ForeignKeyLink) (child parent : CatalogTable)
    (childPosition parentPosition : Nat) (childColumn parentColumn : CatalogColumn)
    (childFound : child.columns[childPosition]? = some childColumn)
    (parentFoundColumn : parent.columns[parentPosition]? = some parentColumn)
    (parentAffinity : parentColumn.affinity = .blob)
    (childAffinity : numericAffinity childColumn.affinity = false) :
    link.LookupScanConsistent child parent (.columns [(childPosition, parentPosition)]) := by
  intro parentRow childRow _ _ _
  have comparison := comparisonAffinity_nonnumeric numericAffinity_blob childAffinity
  simp [childMatches, parentCell, childFound, parentFoundColumn, comparison,
    Resolved.comparisonOperands_blob, parentFound_eq, childValues_eq, childPositions_eq, parentAffinity, numericAffinity_blob,
    indexHolds_eq, indexAffinity_eq, Value.store_blob]

/-- For a single selected column pair whose parent and child both have TEXT affinity,
the scan and lookup agree for every stored row pair with no selected NULL, under the
parent column's collation. The proof uses the child's storedness to remove the lookup's
TEXT conversion; neither operation then changes either cell. -/
theorem ForeignKeyLink.lookupScanConsistent_text (link : ForeignKeyLink) (child parent : CatalogTable)
    (childPosition parentPosition : Nat) (childColumn parentColumn : CatalogColumn)
    (childFound : child.columns[childPosition]? = some childColumn)
    (parentFoundColumn : parent.columns[parentPosition]? = some parentColumn)
    (parentAffinity : parentColumn.affinity = .text) (childAffinity : childColumn.affinity = .text) :
    link.LookupScanConsistent child parent (.columns [(childPosition, parentPosition)]) := by
  intro parentRow childRow _ childStored _
  have stored := childStored.getD childFound
  rw [childAffinity] at stored
  simp only [List.getD_eq_getElem?_getD] at stored
  simp [childMatches, parentCell, childFound, parentFoundColumn, parentAffinity, childAffinity,
    comparisonAffinity_nonnumeric numericAffinity_text numericAffinity_text, numericAffinity_text, Resolved.comparisonOperands_blob, parentFound_eq, childValues_eq, childPositions_eq,
    indexHolds_eq, indexAffinity_eq, stored]

end Belay.Sqlite.Model
