module

import Belay.Sqlite.Model.Catalog.DatabaseFactsLaws
import Belay.Sqlite.Model.Catalog.DatabaseLaws
import Belay.Sqlite.Model.Catalog.StoredCellLaws
import Belay.Sqlite.Model.Catalog.TableChangesLaws
import Belay.Sqlite.Model.Query.Calm.ParentLookupLaws
import Belay.Sqlite.Model.Query.Calm.ParentRemovalLaws
import all Belay.Sqlite.Model.Mutation.ForeignKeys.ComparisonLaws
public import Belay.Sqlite.Model.Mutation.ForeignKeys.ComparisonLaws
public import Belay.Sqlite.Model.Mutation.ForeignKeys.Match

public section

set_option doc.verso true

/-! A deleted parent can invalidate a lookup only through a matching child scan, under the explicit comparison premise. -/

namespace Belay.Sqlite.Model

/-- For every located link and stored child row, an unsatisfied reference after deleting
a present parent row was already unsatisfied or matches that old row in the child scan.
The parent has stored rows and distinct rowids; row storage is aligned; lookup and scan
comparisons agree for all stored row pairs. Proof sketch: a lost lookup must have used the
removed row, and comparison consistency turns that witness into a scan match. -/
theorem ForeignKeyLink.unsatisfied_remove_parent {database : Database} {position : Nat} {parent : Table}
    (present : database.table position = some parent) (aligned : position < database.rows.length)
    (distinct : parent.RowidsDistinct) (stored : parent.RowsStored)
    (old : Row) (member : old ∈ parent.rows) (link : ForeignKeyLink) (key : ParentKey)
    (located : link.parent = .located position key) (child : CatalogTable) (row : Row)
    (childStored : row.Stored child.columns) (consistent : link.LookupScanConsistent child parent.shape key)
    (failed : link.satisfied (database.setRows position (parent.rows.filter (·.rowid != old.rowid))) row = false) :
    link.satisfied database row = false ∨ childMatches child parent.shape link key old row = true := by
  by_cases before : link.satisfied database row = true
  · have null : link.hasNull row.values = false := by
      cases null : link.hasNull row.values with
      | false => rfl
      | true => simp [ForeignKeyLink.satisfied_eq, null] at failed
    have atShape := Database.tableAt_of_table present
    have oldRows : database.rowsAt position = parent.rows := by simp [Database.rowsAt_eq, present]
    have newRows : (database.setRows position (parent.rows.filter (·.rowid != old.rowid))).rowsAt position =
        parent.rows.filter (·.rowid != old.rowid) := by
      simp only [Database.rowsAt_eq, Database.table_setRows _ present aligned, Option.map_some, Option.getD_some]
    have foundBefore : parentFound parent.shape key link row.values parent.rows none = true := by
      simpa only [ForeignKeyLink.satisfied_eq, located, null, Bool.false_or, atShape, oldRows] using before
    have foundAfter : parentFound parent.shape key link row.values
        (parent.rows.filter (·.rowid != old.rowid)) none = false := by
      simpa only [ForeignKeyLink.satisfied_eq, located, null, Bool.false_or, newRows,
        Database.setRows_catalog,
        atShape] using failed
    have lost := parentFound_remove_split parent.shape key link row.values parent.rows old
      (fun candidate inside equal => distinct.row_eq inside member equal) foundBefore
    rcases lost with kept | removed
    · rw [foundAfter] at kept
      contradiction
    · apply Or.inr
      rw [consistent old row ((Table.RowsStored_iff_forall _).mp stored old member) childStored null]
      exact removed
  · exact .inl (Bool.eq_false_iff.mpr before)

end Belay.Sqlite.Model
