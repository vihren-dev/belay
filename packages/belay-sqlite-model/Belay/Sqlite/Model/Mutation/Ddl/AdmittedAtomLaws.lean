module

public import Belay.Sqlite.Model.Mutation.Ddl.TableAtomLaws
import Belay.Sqlite.Model.Catalog.TableMutationLaws
import Belay.Sqlite.Model.Catalog.StoredCellLaws
import Belay.Sqlite.Model.Mutation.Ddl.OutlineDatabaseLaws
import Belay.Sqlite.Model.Mutation.Ddl.DropColumnFactLaws
import Belay.Sqlite.Model.Mutation.Ddl.DropColumnCellLaws
import Belay.Sqlite.Model.Resolution.Ddl.ColumnDropShapeLaws

public section

set_option doc.verso true

/-! The rowid, width, storage and alias properties satisfy the table contract
for empty tables, deletions, renames and column drops (ADR 0022, D3). -/

namespace Belay.Sqlite.Model

/-- "Rowids distinct" is a {name}`TableAtom`. Proof sketch: no rows have no rowids to repeat;
{name}`Table.RowidsDistinct.frame` gives the sublist. -/
theorem Table.rowidsDistinctAtom : TableAtom Table.RowidsDistinct where
  empty table none := by simp [Table.rowidsDistinct_iff_nodup, none]
  sublist _ _ distinct _ sub := distinct.frame sub
  renamed _ _ distinct rows _ := by simpa [Table.rowidsDistinct_iff_nodup, rows] using distinct
  dropped _ _ distinct _ := distinct.dropColumn _

/-- "Rowids in range" is a {name}`TableAtom`. Proof sketch: no rows leave nothing to check; a
sublist has only rows of the first table ({name}`Table.RowidsInRange.frame`). -/
theorem Table.rowidsInRangeAtom : TableAtom Table.RowidsInRange where
  empty table none := (Table.rowidsInRange_iff_forall _).mpr fun row member => by simp [none] at member
  sublist _ _ inRange _ sub := inRange.frame fun _ member => sub.subset member
  renamed _ _ inRange rows _ := by simpa [Table.rowidsInRange_iff_forall, rows] using inRange
  dropped _ _ inRange _ := inRange.dropColumn _

/-- "Rows wide" is a {name}`TableAtom`. Proof sketch: no rows leave nothing to check; a sublist has
only rows of the first table, and the same entry has the same columns
({name}`Table.RowsWide.frame`). -/
theorem Table.rowsWideAtom : TableAtom Table.RowsWide where
  empty table none := (Table.rowsWide_iff_forall _).mpr fun row member => by simp [none] at member
  sublist _ _ wide same sub := wide.frame (fun _ member => sub.subset member) (by rw [same])
  renamed _ _ wide rows same := wide.of_blankNames rows same
  dropped _ _ wide clean := wide.dropColumn clean.inside

/-- "Rows stored" is a {name}`TableAtom`. Proof sketch: as {name}`Table.rowsWideAtom`, with
{name}`Table.RowsStored.frame`. -/
theorem Table.rowsStoredAtom : TableAtom Table.RowsStored where
  empty table none := (Table.RowsStored_iff_forall _).mpr fun row member => by simp [none] at member
  sublist _ _ stored same sub := stored.frame (fun _ member => sub.subset member) (by rw [same])
  renamed _ _ stored rows same := stored.of_blankNames rows same
  dropped _ _ stored _ := stored.dropColumn _

/-- "Rows aliased" is a {name}`TableAtom`. Proof sketch: as {name}`Table.rowsWideAtom`, with
{name}`Table.RowsAliased.frame`. -/
theorem Table.rowsAliasedAtom : TableAtom Table.RowsAliased where
  empty table none := (Table.RowsAliased_iff_forall _).mpr fun row member => by simp [none] at member
  sublist _ _ aliased same sub := aliased.frame (fun _ member => sub.subset member) (by rw [same])
  renamed _ _ aliased rows same := aliased.of_blankNames rows same
  dropped _ _ aliased clean := aliased.dropColumn clean.alias

end Belay.Sqlite.Model
