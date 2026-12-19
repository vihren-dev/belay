module

public import Belay.Sqlite.Model.Catalog.DropShapeLaws
public import Belay.Sqlite.Model.Catalog.ParentSchemaLaws
public import Belay.Sqlite.Model.Query.Calm.RowChecks
import Belay.Sqlite.Model.Catalog.ParentChildLaws
import Belay.Sqlite.Model.Catalog.ParentMapLaws
import Belay.Sqlite.Model.Catalog.StoredCellLaws
import Belay.Sqlite.Model.Catalog.TableMutationLaws
import Belay.Sqlite.Model.Query.Calm.ParentLookupLaws
import all Belay.Sqlite.Model.Query.Calm.RowChecks

public section

set_option doc.verso true

/-! Row references use an explicit parent mapping and require no supporting index. -/

namespace Belay.Sqlite.Model

/-- For every declared foreign key and stored child row, the supplied mapping finds a parent
row or a selected child key cell is NULL. Located comparisons select the NULL-test columns;
missing or mismatched targets use declaration columns and reject non-NULL keys. No keys or
no rows makes this true. Parent rows and column definitions come from the database; indexes
do not. Use {name}`Catalog.foreignKeyMapping` for current parent choices. -/
def Table.RowReferencesHold (mapping : ForeignKeyMapping) (database : Database) (position : Nat)
    (table : Table) : Prop :=
  ∀ key ∈ table.shape.allForeignKeys, ∀ row ∈ table.rows,
    (mapping.link position key).satisfied database row = true

/-- Every table and each of its declared foreign keys satisfies {name}`Table.RowReferencesHold`
under the supplied mapping. A database without foreign keys satisfies this fact. The mapping
cannot remove a declaration from this quantification. -/
def Database.RowReferencesHold (mapping : ForeignKeyMapping) (database : Database) : Prop :=
  database.EveryTable fun position table => table.RowReferencesHold mapping database position

/-- Execute {name}`Table.RowReferencesHold` by checking every declared key and stored row. -/
def Table.rowReferencesHold (mapping : ForeignKeyMapping) (database : Database) (position : Nat)
    (table : Table) : Bool :=
  table.shape.allForeignKeys.all fun key => table.rows.all ((mapping.link position key).satisfied database)

/-- For every mapping, database, position and table, the row check returns true exactly when
{name}`Table.RowReferencesHold` holds. Proof sketch: expand each finite universal check. -/
theorem Table.rowReferencesHold_iff (mapping : ForeignKeyMapping) (database : Database) (position : Nat)
    (table : Table) : table.rowReferencesHold mapping database position = true ↔
      table.RowReferencesHold mapping database position := by
  simp [Table.rowReferencesHold, Table.RowReferencesHold]

/-- Decide a table's row-reference fact with its executable check. -/
instance Table.decidableRowReferencesHold (mapping : ForeignKeyMapping) (database : Database) (position : Nat)
    (table : Table) : Decidable (table.RowReferencesHold mapping database position) :=
  decidable_of_iff _ (table.rowReferencesHold_iff mapping database position)

/-- Check {name}`Database.RowReferencesHold` at every table position. -/
def Database.rowReferencesHold (mapping : ForeignKeyMapping) (database : Database) : Bool :=
  database.everyTable fun position table => table.rowReferencesHold mapping database position

/-- For every mapping and database, the database row check returns true exactly when every
table satisfies the row atom. Proof sketch: apply the finite table traversal equivalence. -/
theorem Database.rowReferencesHold_iff (mapping : ForeignKeyMapping) (database : Database) :
    database.rowReferencesHold mapping = true ↔ database.RowReferencesHold mapping :=
  database.everyTable_iff fun position table => table.rowReferencesHold_iff mapping database position

/-- Decide the database row-reference fact with its executable check. -/
instance Database.decidableRowReferencesHold (mapping : ForeignKeyMapping) (database : Database) :
    Decidable (database.RowReferencesHold mapping) :=
  decidable_of_iff _ (database.rowReferencesHold_iff mapping)

/-- For every table, mapping, position and database, row references hold exactly
when every stored row satisfies the mapped link for every declared foreign key.
Proof sketch: unfold the table predicate. -/
theorem Table.RowReferencesHold_iff (mapping : ForeignKeyMapping) (database : Database) (position : Nat)
    (table : Table) :
    table.RowReferencesHold mapping database position ↔
      ∀ key ∈ table.shape.allForeignKeys, ∀ row ∈ table.rows,
        (mapping.link position key).satisfied database row = true := Iff.rfl

/-- For every mapping and database, the database predicate holds exactly when
each table at its stored position has the corresponding property. Proof sketch:
unfold the database predicate and apply {name}`Database.EveryTable_iff`. -/
theorem Database.RowReferencesHold_iff (mapping : ForeignKeyMapping) (database : Database) :
    database.RowReferencesHold mapping ↔ ∀ position table, database.table position = some table →
      table.RowReferencesHold mapping database position :=
  database.EveryTable_iff _

/-! Frame laws for row-reference validity. Each surviving child declaration keeps the parent
definition and rows that its supplied comparison reads. -/

/-- For a located parent target, the transported position has the same parent-column definitions
and stored rows in the two databases. Missing and mismatched targets require nothing because
their comparisons find no parent. Supporting indexes are not read. -/
def ParentLink.RowFrame (move : Nat → Nat) (before after : Database) : ParentLink → Prop
  | .located position _ =>
    (after.catalog.tableAt (move position)).map (·.columns) = (before.catalog.tableAt position).map (·.columns) ∧
      after.rowsAt (move position) = before.rowsAt position
  | .missing | .mismatch _ => True

/-- For any position mapping and databases, equality of column definitions and
rows at each located parent suffices for the row frame. Proof sketch: missing
and mismatched links read no parent data. The located case uses the premise. -/
theorem ParentLink.rowFrame_of_located {move : Nat → Nat} {before after : Database}
    {link : ParentLink}
    (kept : ∀ position key, link = .located position key →
      (after.catalog.tableAt (move position)).map (·.columns) =
        (before.catalog.tableAt position).map (·.columns) ∧
      after.rowsAt (move position) = before.rowsAt position) :
    link.RowFrame move before after := by
  cases link with
  | missing | mismatch _ => trivial
  | located position key => exact kept position key rfl

/-- For every pair of databases, parent link, child key and row, transporting the link keeps
satisfaction equal when its parent-column definitions and rows agree. Child positions do not
affect a row comparison. Proof sketch: missing targets use only the original NULL test;
located targets use the same rowid or column comparison on equal parent data. -/
theorem ForeignKeyLink.satisfied_transport (before after : Database) (move : Nat → Nat)
    (link : ForeignKeyLink) (child : Nat) (row : Row) (frame : link.parent.RowFrame move before after) :
    ({ link with child, parent := link.parent.transport move }).satisfied after row =
      link.satisfied before row := by
  rcases link with ⟨oldChild, declaration, parent⟩
  cases parent with
  | missing => simp [ParentLink.transport_eq, ForeignKeyLink.satisfied, ForeignKeyLink.hasNull]
  | mismatch _ => simp [ParentLink.transport_eq, ForeignKeyLink.satisfied, ForeignKeyLink.hasNull]
  | located position key =>
    obtain ⟨columns, rows⟩ := frame
    cases oldShape : before.catalog.tableAt position <;>
      cases newShape : after.catalog.tableAt (move position) <;>
      simp only [oldShape, newShape, Option.map_none, Option.map_some, Option.some.injEq] at columns
    all_goals try contradiction
    · cases key <;> simp [ForeignKeyLink.satisfied, ParentLink.transport_eq, oldShape, newShape,
        ForeignKeyLink.hasNull, childValues, childPositions_eq]
    · simp only [ForeignKeyLink.satisfied, ParentLink.transport_eq, oldShape, newShape, rows]
      cases key <;> simp only [parentFound, childValues, childPositions_eq, ForeignKeyLink.hasNull]
      congr 3
      funext candidate
      simp only [indexHolds, columns]

/-- The input dependencies for carrying a table's row-reference fact to another table:
every new declaration and row already occurs in the old table; each new mapping is the
transported old mapping; and every located parent retains its columns and rows. Empty new
tables need no row correspondence, but declarations and mappings are still compared. -/
structure Table.RowReferenceFrame (before after : Database) (oldMapping newMapping : ForeignKeyMapping)
    (move : Nat → Nat) (oldPosition position : Nat) (oldTable table : Table) : Prop where
  /-- Each new declaration already occurs in the old table. -/
  declarations : ∀ key ∈ table.shape.allForeignKeys, key ∈ oldTable.shape.allForeignKeys
  /-- Each new stored row already occurs in the old table. -/
  rows : ∀ row ∈ table.rows, row ∈ oldTable.rows
  /-- Every new declared mapping is the old mapping with its parent position transported. -/
  mapping : ∀ key ∈ table.shape.allForeignKeys,
    newMapping.parent position key = (oldMapping.parent oldPosition key).transport move
  /-- Every located parent read by a new declaration retains its columns and stored rows. -/
  parents : ∀ key ∈ table.shape.allForeignKeys,
    (oldMapping.parent oldPosition key).RowFrame move before after

/-- For every table row-reference fact and frame, the target table has the row-reference fact
under the new mapping. Proof sketch: each target key and row occurs in the source table, and
the parent frame makes its transported comparison equal. -/
theorem Table.RowReferencesHold.frame {before after : Database} {oldMapping newMapping : ForeignKeyMapping}
    {move : Nat → Nat} {oldPosition position : Nat} {oldTable table : Table}
    (holds : oldTable.RowReferencesHold oldMapping before oldPosition)
    (frame : Table.RowReferenceFrame before after oldMapping newMapping move oldPosition position oldTable table) :
    table.RowReferencesHold newMapping after position := by
  rw [Table.RowReferencesHold_iff] at holds ⊢
  intro key declared row member
  have comparison := ForeignKeyLink.satisfied_transport before after move
    ⟨oldPosition, key, oldMapping.parent oldPosition key⟩ position row (frame.parents key declared)
  have same : newMapping.link position key =
      { child := position, key, parent := (oldMapping.parent oldPosition key).transport move } := by
    simp [ForeignKeyMapping.link_eq, frame.mapping key declared]
  simp only [ForeignKeyMapping.link_eq] at holds
  rw [same, comparison]
  exact holds key (frame.declarations key declared) row (frame.rows row member)

/-- If every target table is framed by a source table and the source database has the row fact,
then the target database has it under the new mapping. Positions may change through the
explicit transport. Proof sketch: apply the table frame at each target table. -/
theorem Database.RowReferencesHold.frame {before after : Database} {oldMapping newMapping : ForeignKeyMapping}
    {move : Nat → Nat} (holds : before.RowReferencesHold oldMapping)
    (frames : ∀ position table, after.table position = some table →
      ∃ oldPosition oldTable, before.table oldPosition = some oldTable ∧
        Table.RowReferenceFrame before after oldMapping newMapping move oldPosition position oldTable table) :
    after.RowReferencesHold newMapping := by
  rw [Database.RowReferencesHold_iff] at holds ⊢
  intro position table present
  obtain ⟨oldPosition, oldTable, found, frame⟩ := frames position table present
  exact (holds oldPosition oldTable found).frame frame

/-! When a supplied mapping checks exactly the same rows as the catalog's own selection. -/

/-- For every database, position and table present there, the row fact with the selected
mapping says exactly that each engine child link is satisfied by every stored row. Proof
sketch: each catalog link corresponds to one declared key, and both use the same parent. -/
theorem Table.rowReferencesHold_selected_iff (database : Database) (position : Nat) (table : Table)
    (present : database.table position = some table) :
    table.RowReferencesHold database.catalog.foreignKeyMapping database position ↔
      ∀ link ∈ childLinks database.catalog.foreignKeyLinks position, ∀ row ∈ table.rows,
        link.satisfied database row = true := by
  have shape : database.catalog.tableAt position = some table.shape := by
    rw [Database.table_eq] at present
    obtain ⟨shape, atShape, rfl⟩ := Option.map_eq_some_iff.mp present
    exact atShape
  rw [Table.RowReferencesHold_iff]
  constructor
  · intro holds link member row inRows
    obtain ⟨child, selected, found, atFound, declared⟩ :=
      (database.catalog.mem_childLinks_iff position link).mp member
    have same : found = table.shape := Option.some.inj (atFound.symm.trans shape)
    subst found
    rw [← ForeignKeyMapping.selected_satisfied database link row selected, child]
    exact holds link.key declared row inRows
  · intro holds key declared row inRows
    apply holds (database.catalog.foreignKeyMapping.link position key) ?_ row inRows
    apply (database.catalog.mem_childLinks_iff position _).mpr
    simp only [ForeignKeyMapping.link_eq, Catalog.foreignKeyMapping_parent, true_and]
    exact ⟨table.shape, shape, declared⟩

/-- For any supplied mapping compatible with a database's parent schemas, row truth
under that mapping is equivalent to row truth under the catalog-selected mapping. Empty
child tables still require schema compatibility. Proof sketch: compatibility equates each
declared parent comparison; substitute it in both directions of the row fact. -/
theorem Database.ParentSchemasCompatible.rowReferences_iff_selected {database : Database} {mapping : ForeignKeyMapping}
    (compatible : database.ParentSchemasCompatible mapping) :
    database.RowReferencesHold mapping ↔ database.RowReferencesHold database.catalog.foreignKeyMapping := by
  simp only [Database.ParentSchemasCompatible_iff, Table.ParentSchemasCompatible_iff] at compatible
  simp only [Database.RowReferencesHold_iff, Table.RowReferencesHold_iff]
  constructor <;> intro holds position table found key declared row member
  all_goals
    have same := (compatible position table found key declared).2
    simpa only [ForeignKeyMapping.link_eq, Catalog.foreignKeyMapping_parent, same] using
      holds position table found key declared row member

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

/-- Every selected foreign-key link has another child table, and every located parent
has another position than the target. Missing and mismatched parents impose no parent
condition. No links makes this true. Use this sufficient footprint condition for plain
writes with enforcement off; the execution API still permits writes within the footprint. -/
def Catalog.ForeignKeyOutside (catalog : Catalog) (target : Nat) : Prop :=
  ∀ link ∈ catalog.foreignKeyLinks, link.child ≠ target ∧
    ∀ parent key, link.parent = .located parent key → parent ≠ target

/-- For any database, rows and target outside all selected FK child/parent reads,
replacing the target rows leaves the total violation count unchanged. No admission or
uniqueness premise is needed. Proof sketch: each link reads identical child rows and its
satisfaction test reads identical parent rows; sum the identical counts. -/
theorem Database.foreignKeyViolations_setRows_outside (database : Database) (target : Nat) (rows : List Row)
    (outside : database.catalog.ForeignKeyOutside target) :
    (database.setRows target rows).foreignKeyViolations = database.foreignKeyViolations := by
  rw [Database.foreignKeyViolations_eq, Database.foreignKeyViolations_eq, Database.setRows_catalog]
  apply congrArg List.sum
  apply List.map_congr_left
  intro link member
  have cells : (database.setRows target rows).rowsAt link.child = database.rowsAt link.child := by
    simp only [Database.rowsAt_eq, database.table_setRows_other rows (outside link member).1]
  rw [cells]
  apply List.countP_congr
  intro row _
  rw [link.satisfied_setRows_other database target rows row (outside link member).2]

/-- For any database with valid selected row references, an effect database that only
replaces rows outside the FK footprint retains valid selected references. A result equal
to the input needs no write reasoning. Proof sketch: split the rows-only frame and use
zero-count correspondence with the exact outside-footprint count frame. -/
theorem Database.RowReferencesHold.rowsOnlyAt {database after : Database} {target : Nat}
    (holds : database.RowReferencesHold database.catalog.foreignKeyMapping)
    (outside : database.catalog.ForeignKeyOutside target) (only : database.RowsOnlyAt target after) :
    after.RowReferencesHold after.catalog.foreignKeyMapping := by
  rcases (database.rowsOnlyAt_iff target after).mp only with rfl | ⟨_, rows, _, rfl⟩
  · exact holds
  · apply (Database.foreignKeyViolations_zero _).mp
    rw [database.foreignKeyViolations_setRows_outside target rows outside]
    exact database.foreignKeyViolations_zero.mpr holds

end Belay.Sqlite.Model
