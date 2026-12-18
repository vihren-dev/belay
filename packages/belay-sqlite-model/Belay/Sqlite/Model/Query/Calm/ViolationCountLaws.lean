module

public import Belay.Sqlite.Model.Query.Calm.RowReferenceLaws
import Belay.Sqlite.Model.Catalog.ChildMembershipLaws
import Belay.Sqlite.Model.Catalog.ChildLinkLaws
import Belay.Sqlite.Model.Catalog.DatabaseLaws
import Belay.Sqlite.Model.Catalog.StoredCellLaws
import Belay.Sqlite.Model.Catalog.TableChangesLaws
import Belay.Sqlite.Model.Query.Calm.SelectedReferenceLaws
import Belay.Sqlite.Model.Query.Calm.ParentLookupLaws

public section

set_option doc.verso true

namespace Belay.Sqlite.Model

/-- For every link and child row, replacing rows at a position that is not its located
parent leaves satisfaction unchanged. Missing and incompatible parents also remain unchanged.
Proof sketch: satisfaction reads only the selected parent's rows and the unchanged catalog. -/
theorem ForeignKeyLink.satisfied_setRows_other (link : ForeignKeyLink) (database : Database)
    (target : Nat) (rows : List Row) (row : Row)
    (untouched : ∀ parent key, link.parent = .located parent key → parent ≠ target) :
    link.satisfied (database.setRows target rows) row = link.satisfied database row := by
  cases selected : link.parent with
  | missing => simp [ForeignKeyLink.satisfied_eq, selected]
  | mismatch parent => simp [ForeignKeyLink.satisfied_eq, selected]
  | located parent key =>
    have same : (database.setRows target rows).rowsAt parent = database.rowsAt parent := by
      simp only [Database.rowsAt_eq, database.table_setRows_other rows (untouched parent key selected)]
    simp only [ForeignKeyLink.satisfied_eq, selected, same, Database.setRows_catalog]

/-- Count every unsatisfied child row and foreign-key declaration using the catalog-selected
mapping. This includes violations from several tables, even when the pragma's unspecified
cross-table order prevents an exact output. A database with valid references has count zero. -/
def Database.foreignKeyViolations (database : Database) : Nat :=
  (database.catalog.foreignKeyLinks.map fun link =>
    (database.rowsAt link.child).countP fun row => !link.satisfied database row).sum

/-- For every database, the total violation count is zero exactly when every declared foreign
key of every stored child row is satisfied under the catalog-selected mapping. Parent-schema
compatibility is independent. Proof sketch: a sum of nonnegative counts is zero exactly when
every selected link is satisfied by all of its child rows; the catalog-link correspondence
gives the table and database row-reference facts. -/
theorem Database.foreignKeyViolations_zero (database : Database) :
    database.foreignKeyViolations = 0 ↔ database.RowReferencesHold database.catalog.foreignKeyMapping := by
  simp only [Database.foreignKeyViolations, List.sum_eq_zero_iff_forall_eq_nat, List.mem_map,
    forall_exists_index, and_imp, forall_apply_eq_imp_iff₂, List.countP_eq_zero,
    Bool.not_eq_true]
  rw [Database.RowReferencesHold_iff]
  constructor
  · intro all position table present
    apply (Table.rowReferencesHold_selected_iff database position table present).mpr
    intro link member row found
    obtain ⟨inLinks, same⟩ := (mem_childLinks_iff _ _ _).mp member
    have inRows : row ∈ database.rowsAt link.child := by
      simpa only [same, Database.rowsAt_eq, present, Option.map_some, Option.getD_some] using found
    simpa using all link inLinks row inRows
  · intro holds link member row found
    have childMember : link ∈ childLinks database.catalog.foreignKeyLinks link.child := by
      exact (mem_childLinks_iff _ _ _).mpr ⟨member, rfl⟩
    obtain ⟨_, _, shape, atShape, _⟩ := (database.catalog.mem_childLinks_iff _ _).mp childMember
    have present : database.table link.child = some { shape, rows := database.rows.getD link.child [] } := by
      simp only [Database.table_eq, atShape, Option.map_some]
    have selected := (Table.rowReferencesHold_selected_iff database link.child _ present).mp
      (holds link.child _ present)
    have inRows : row ∈ ({ shape, rows := database.rows.getD link.child [] } : Table).rows := by
      simpa only [Database.rowsAt_eq, present, Option.map_some, Option.getD_some] using found
    simpa using selected link childMember row inRows

/-- For every database, the total violation count sums the number of unsatisfied
child rows for each link. Proof sketch: unfold the count. -/
theorem Database.foreignKeyViolations_eq (database : Database) :
    database.foreignKeyViolations = (database.catalog.foreignKeyLinks.map fun link =>
      (database.rowsAt link.child).countP fun row => !link.satisfied database row).sum := by rfl

end Belay.Sqlite.Model
