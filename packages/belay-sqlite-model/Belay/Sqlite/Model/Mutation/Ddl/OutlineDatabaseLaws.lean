module

public import Belay.Sqlite.Model.Mutation.Ddl.CatalogChanges
public import Belay.Sqlite.Model.Mutation.Writes.LiteralDomain
import Belay.Sqlite.Model.Catalog.CatalogLookupLaws
import Belay.Sqlite.Model.Catalog.KeyReadLaws
import Belay.Sqlite.Model.Catalog.StoredCellLaws
import Belay.Sqlite.Model.Query.Calm.ParentLookupLaws
import all Belay.Sqlite.Model.Mutation.Ddl.CatalogChanges
import all Belay.Sqlite.Model.Mutation.Writes.LiteralDomain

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

/-! The facts about the rows of one table that a rename keeps. A rename writes names only
({lit}`CatalogOutline`), and these facts read the columns of the table by position: their NOT NULL
flag, strict type, affinity and rowid alias, the conditions of the CHECK constraints, and the
number of columns. A table with the same rows and the same shape after
{lit}`CatalogTable.blankNames` has each of these facts when the other table has it. -/

/-- For every pair of tables with one shape after {name}`CatalogTable.blankNames`, and every column of one
at a position: the other has a column at the position with the same blanked form. Proof sketch: the
columns of the blanked tables are equal lists, and the entry of a mapped list at a position is the
mapped entry. -/
theorem CatalogTable.column_of_blankNames {first second : CatalogTable}
    (same : first.blankNames = second.blankNames) {position : Nat} {column : CatalogColumn}
    (found : first.columns[position]? = some column) :
    ∃ other, second.columns[position]? = some other ∧ other.blankNames = column.blankNames := by
  have columns := congrArg (fun table => table.columns[position]?) same
  simp only [CatalogTable.blankNames, List.getElem?_map, found, Option.map_some] at columns
  cases other : second.columns[position]? with
  | none => simp [other] at columns
  | some value =>
    simp only [other, Option.map_some, Option.some.injEq] at columns
    exact ⟨value, rfl, columns.symm⟩

/-- For every pair of tables with one shape after {name}`CatalogTable.blankNames`: the same number of
columns. Proof sketch: the lengths of the blanked column lists. -/
theorem CatalogTable.columns_length_of_blankNames {first second : CatalogTable}
    (same : first.blankNames = second.blankNames) : first.columns.length = second.columns.length := by
  simpa [CatalogTable.blankNames] using congrArg (fun table => table.columns.length) same

/-- For every pair of tables with one shape after {name}`CatalogTable.blankNames`: the same rowid alias.
Proof sketch: the field is not blanked. -/
theorem CatalogTable.rowidAlias_of_blankNames {first second : CatalogTable}
    (same : first.blankNames = second.blankNames) : first.rowidAlias = second.rowidAlias :=
  congrArg (fun table => table.rowidAlias) same

/-- The blanked table has the blanked CHECK constraints of the table. Proof sketch: the lists of
the columns map and flatten. -/
theorem CatalogTable.allChecks_blankNames (table : CatalogTable) :
    table.blankNames.allChecks = table.allChecks.map CheckConstraint.blankNames := by
  simp [CatalogTable.allChecks_eq, CatalogTable.blankNames, List.flatMap_map, List.map_flatMap, CatalogColumn.blankNames]

/-- For every pair of tables with one shape after {name}`CatalogTable.blankNames` and every CHECK constraint
of the second: the first has one with the same condition. Proof sketch: the blanked CHECK lists are
equal ({name}`CatalogTable.allChecks_blankNames`), and blanking keeps the condition. -/
theorem CatalogTable.check_of_blankNames {first second : CatalogTable}
    (same : first.blankNames = second.blankNames) {check : CheckConstraint} (member : check ∈ second.allChecks) :
    ∃ other ∈ first.allChecks, other.condition = check.condition := by
  have checks := congrArg CatalogTable.allChecks same
  rw [CatalogTable.allChecks_blankNames, CatalogTable.allChecks_blankNames] at checks
  have blanked : check.blankNames ∈ first.allChecks.map CheckConstraint.blankNames := by
    rw [checks]
    exact List.mem_map_of_mem member
  obtain ⟨other, found, equal⟩ := List.mem_map.mp blanked
  exact ⟨other, found, by simpa [CheckConstraint.blankNames] using congrArg (fun check => check.condition) equal⟩

/-- For every pair of tables with the same rows and one shape after {name}`CatalogTable.blankNames`: if
the first table has {name}`Table.NotNull`, the second has it. Proof sketch: a column of the second
table at a position is the blanked form of one of the first, which has the same NOT NULL flag. -/
theorem Table.NotNull.of_blankNames {first second : Table} (rows : second.rows = first.rows)
    (same : first.shape.blankNames = second.shape.blankNames) (holds : first.NotNull) : second.NotNull := by
  rw [Table.NotNull_iff_forall] at holds ⊢
  intro row member position column value found cell flagged
  rw [rows] at member
  obtain ⟨other, foundFirst, blanked⟩ := CatalogTable.column_of_blankNames same.symm found
  have flag := congrArg CatalogColumn.notNull blanked
  exact holds row member position other value foundFirst cell (flag.trans flagged)

/-- For every pair of tables with the same rows and one shape after {name}`CatalogTable.blankNames`: if
the first table has {name}`Table.TypesFit`, the second has it. Proof sketch: as
{name}`Table.NotNull.of_blankNames`, with the strict type. -/
theorem Table.TypesFit.of_blankNames {first second : Table} (rows : second.rows = first.rows)
    (same : first.shape.blankNames = second.shape.blankNames) (holds : first.TypesFit) : second.TypesFit := by
  rw [Table.TypesFit_iff_forall] at holds ⊢
  intro row member position column value found cell
  rw [rows] at member
  obtain ⟨other, foundFirst, blanked⟩ := CatalogTable.column_of_blankNames same.symm found
  have strict := congrArg CatalogColumn.strictType blanked
  have fits := holds row member position other value foundFirst cell
  simpa [CatalogColumn.blankNames] using strict ▸ fits

/-- For every pair of tables with the same rows and one shape after {name}`CatalogTable.blankNames`: if
the first table has {name}`Table.ChecksHold`, the second has it. Proof sketch: a CHECK constraint
of the second table has the condition of one of the first
({name}`CatalogTable.check_of_blankNames`), and the check reads the condition only. -/
theorem Table.ChecksHold.of_blankNames {first second : Table} (rows : second.rows = first.rows)
    (same : first.shape.blankNames = second.shape.blankNames) (holds : first.ChecksHold) : second.ChecksHold := by
  intro row member check checkMember
  rw [rows] at member
  obtain ⟨other, otherMember, condition⟩ := CatalogTable.check_of_blankNames same checkMember
  have kept := holds row member other otherMember
  simpa [LiteralData.checkHolds_eq, condition] using kept

/-! The facts about the rows of a database that a rename keeps. A database with the catalog of a
rename and the rows of the database before it has the facts about the rows of every table that
the database had, when the two catalogs have one outline ({lit}`CatalogOutline`): the tables are
at the same positions, with the same rows and the same shapes after the names are taken out. -/

/-- For every table of the database and the same table of a database that has another catalog
with one outline: the tables have the same rows and one shape after
{lit}`CatalogTable.blankNames`. Proof sketch: {name}`Catalog.tableAt_of_outline` at the position,
and the rows are the rows of the position in both databases. -/
theorem Database.table_of_outline {database : Database} {renamed : Catalog}
    (same : renamed.outline = database.catalog.outline) {position : Nat} {second : Table}
    (found : ({ database with catalog := renamed } : Database).table position = some second) :
    ∃ first, database.table position = some first ∧ second.rows = first.rows ∧
      first.shape.blankNames = second.shape.blankNames := by
  have shapes := Catalog.tableAt_of_outline same position
  simp only [Database.table_eq] at found ⊢
  cases renamedShape : renamed.tableAt position with
  | none => simp [renamedShape] at found
  | some shape =>
    simp only [renamedShape, Option.map_some, Option.some.injEq] at found
    subst found
    cases oldShape : database.catalog.tableAt position with
    | none => simp [renamedShape, oldShape] at shapes
    | some oldTable =>
      simp only [renamedShape, oldShape, Option.map_some, Option.some.injEq] at shapes
      exact ⟨_, rfl, rfl, shapes.symm⟩

/-- For every fact about one table that holds again for a table with the same rows and one shape
after {lit}`CatalogTable.blankNames`, every database that has it in every table, and every catalog
with the outline of its catalog: the database with that catalog has it in every table. Proof
sketch: a table of the new database comes from a table of the old one
({name}`Database.table_of_outline`). -/
theorem Database.EveryTable.of_outline {fact : Nat → Table → Prop}
    (kept : ∀ position first second, second.rows = first.rows →
      first.shape.blankNames = second.shape.blankNames → fact position first → fact position second)
    {database : Database} (every : database.EveryTable fact) {renamed : Catalog}
    (same : renamed.outline = database.catalog.outline) :
    ({ database with catalog := renamed } : Database).EveryTable fact := by
  rw [Database.EveryTable_iff] at every ⊢
  intro position second found
  obtain ⟨first, present, rows, shapes⟩ := Database.table_of_outline same found
  exact kept position first second rows shapes (every position first present)

/-- For every shaped database and every catalog with the outline of its catalog: the database with
that catalog is shaped ({name}`Database.RowsShaped`). Proof sketch: the catalog has the same
length, and a position without a table in the new catalog is one in the old catalog
({name}`Catalog.tableAt_of_outline`). -/
theorem Database.RowsShaped.of_outline {database : Database} (shaped : database.RowsShaped) {renamed : Catalog}
    (same : renamed.outline = database.catalog.outline) :
    ({ database with catalog := renamed } : Database).RowsShaped := by
  rw [Database.RowsShaped_iff] at shaped ⊢
  refine ⟨shaped.1.trans (Catalog.length_of_outline same).symm, fun position none => ?_⟩
  have shapes := Catalog.tableAt_of_outline same position
  rw [none] at shapes
  cases old : database.catalog.tableAt position with
  | none => exact shaped.2 position old
  | some table => simp [old] at shapes

/-- For every pair of tables with the same rows and one shape after {lit}`CatalogTable.blankNames`: if the
first has {name}`Table.RowsWide`, the second has it. Proof sketch: the numbers of columns are equal
({name}`CatalogTable.columns_length_of_blankNames`). -/
theorem Table.RowsWide.of_blankNames {first second : Table} (rows : second.rows = first.rows)
    (same : first.shape.blankNames = second.shape.blankNames) (holds : first.RowsWide) : second.RowsWide := by
  rw [Table.rowsWide_iff_forall] at holds ⊢
  intro row member
  rw [rows] at member
  exact (holds row member).trans (CatalogTable.columns_length_of_blankNames same)

/-- For every pair of tables with the same rows and one shape after {lit}`CatalogTable.blankNames`: if the
first has {name}`Table.RowsStored`, the second has it. Proof sketch: a column of the second table
at a position is the blanked form of a column of the first, with the same affinity. -/
theorem Table.RowsStored.of_blankNames {first second : Table} (rows : second.rows = first.rows)
    (same : first.shape.blankNames = second.shape.blankNames) (holds : first.RowsStored) : second.RowsStored := by
  rw [Table.RowsStored_iff_forall] at holds ⊢
  intro row member
  rw [Row.Stored_iff]
  intro position column value found cell
  rw [rows] at member
  obtain ⟨other, foundFirst, blanked⟩ := CatalogTable.column_of_blankNames same.symm found
  have affinity : column.affinity = other.affinity := by
    have strict := congrArg CatalogColumn.strictType blanked
    have declared := congrArg CatalogColumn.declaredType blanked
    simp only [CatalogColumn.blankNames] at strict declared
    simp [CatalogColumn.affinity_eq, strict, declared]
  rw [affinity]
  exact (Row.Stored_iff _ _).mp (holds row member) position other value foundFirst cell

/-- For every pair of tables with the same rows and one shape after {lit}`CatalogTable.blankNames`: if the
first has {name}`Table.RowsAliased`, the second has it. Proof sketch: the rowid alias is not
blanked ({name}`CatalogTable.rowidAlias_of_blankNames`). -/
theorem Table.RowsAliased.of_blankNames {first second : Table} (rows : second.rows = first.rows)
    (same : first.shape.blankNames = second.shape.blankNames) (holds : first.RowsAliased) : second.RowsAliased := by
  rw [Table.RowsAliased_iff_forall] at holds ⊢
  intro row member
  rw [rows] at member
  rw [← CatalogTable.rowidAlias_of_blankNames same]
  exact holds row member

/-- For every database with {name}`Database.RowidsDistinct` and every catalog with the outline of its
catalog: the database with that catalog has it. Proof sketch: the rows are the same
({name}`Database.EveryTable.of_outline`). -/
theorem Database.RowidsDistinct.of_outline {database : Database} (holds : database.RowidsDistinct) {renamed : Catalog}
    (same : renamed.outline = database.catalog.outline) :
    ({ database with catalog := renamed } : Database).RowidsDistinct := by
  rw [Database.RowidsDistinct_iff] at holds ⊢
  exact Database.EveryTable.of_outline (fun _ _ _ rows _ distinct => by simpa [Table.rowidsDistinct_iff_nodup, rows] using distinct)
    holds same

/-- For every database with {name}`Database.RowidsInRange` and every catalog with the outline of its
catalog: the database with that catalog has it. Proof sketch: the rows are the same
({name}`Database.EveryTable.of_outline`). -/
theorem Database.RowidsInRange.of_outline {database : Database} (holds : database.RowidsInRange) {renamed : Catalog}
    (same : renamed.outline = database.catalog.outline) :
    ({ database with catalog := renamed } : Database).RowidsInRange := by
  rw [Database.RowidsInRange_iff] at holds ⊢
  exact Database.EveryTable.of_outline (fun _ _ _ rows _ inRange => by simpa [Table.rowidsInRange_iff_forall, rows] using inRange)
    holds same

/-- For every database with {name}`Database.RowsWide` and every catalog with the outline of its
catalog: the database with that catalog has it ({name}`Table.RowsWide.of_blankNames`). -/
theorem Database.RowsWide.of_outline {database : Database} (holds : database.RowsWide) {renamed : Catalog}
    (same : renamed.outline = database.catalog.outline) :
    ({ database with catalog := renamed } : Database).RowsWide := by
  rw [Database.RowsWide_iff] at holds ⊢
  exact Database.EveryTable.of_outline (fun _ _ _ rows shapes wide => Table.RowsWide.of_blankNames rows shapes wide) holds same

/-- For every database with {name}`Database.RowsStored` and every catalog with the outline of its
catalog: the database with that catalog has it ({name}`Table.RowsStored.of_blankNames`). -/
theorem Database.RowsStored.of_outline {database : Database} (holds : database.RowsStored) {renamed : Catalog}
    (same : renamed.outline = database.catalog.outline) :
    ({ database with catalog := renamed } : Database).RowsStored := by
  rw [Database.RowsStored_iff] at holds ⊢
  exact Database.EveryTable.of_outline (fun _ _ _ rows shapes stored => Table.RowsStored.of_blankNames rows shapes stored) holds same

/-- For every database with {name}`Database.RowsAliased` and every catalog with the outline of its
catalog: the database with that catalog has it ({name}`Table.RowsAliased.of_blankNames`). -/
theorem Database.RowsAliased.of_outline {database : Database} (holds : database.RowsAliased) {renamed : Catalog}
    (same : renamed.outline = database.catalog.outline) :
    ({ database with catalog := renamed } : Database).RowsAliased := by
  rw [Database.RowsAliased_iff] at holds ⊢
  exact Database.EveryTable.of_outline (fun _ _ _ rows shapes aliased => Table.RowsAliased.of_blankNames rows shapes aliased) holds same

/-! The unique keys that a rename keeps. The unique keys of a table are the keys of its primary
key and its UNIQUE constraints, with the collations of their columns, and the unique indexes on it.
A rename changes no position and no collation, so the keys of a table after a rename are the keys
before it, and a database with the rows of a database with unique keys has unique keys. -/

/-- For every pair of tables with one shape after {lit}`CatalogTable.blankNames`: the same collation for
the column at each position. Proof sketch: the lists of collations are the collations of the
blanked column lists, which are equal. -/
theorem CatalogTable.collations_of_blankNames {first second : CatalogTable}
    (same : first.blankNames = second.blankNames) :
    first.columns.map (·.collation) = second.columns.map (·.collation) := by
  have columns := congrArg (fun table => table.columns.map (·.collation)) same
  simpa [CatalogTable.blankNames, Function.comp_def, CatalogColumn.blankNames] using columns

/-- For every function whose value depends on a mapped form of its argument only, and every two
lists with one mapped form: the lists give one list of values. Proof sketch: the list of values is
the list of values of the mapped list ({name}`List.filterMap_map`). -/
theorem List.filterMap_of_map_eq {first second : List α} {g : α → β} {h : β → Option γ} {f : α → Option γ}
    (depends : ∀ item, f item = h (g item)) (same : first.map g = second.map g) :
    first.filterMap f = second.filterMap f := by
  have rewritten : f = h ∘ g := funext depends
  rw [rewritten, ← List.filterMap_map, ← List.filterMap_map, same]

/-- For every catalogs with one outline, position and tables with one shape after
{lit}`CatalogTable.blankNames`: the new catalog has the unique keys ({name}`Catalog.uniqueKeys`)
that the old catalog has. Proof sketch: the primary key, the UNIQUE constraints and the collations
of the columns are not blanked, and the unique indexes of a catalog depend on the outline only. -/
theorem Catalog.uniqueKeys_of_outline {old new : Catalog} (same : new.outline = old.outline) (position : Nat)
    {first second : CatalogTable} (shapes : first.blankNames = second.blankNames) :
    new.uniqueKeys position second = old.uniqueKeys position first := by
  have primary := congrArg (fun table => table.primaryKey) shapes
  have unique := congrArg (fun table => table.uniqueKeys) shapes
  have collations := CatalogTable.collations_of_blankNames shapes
  simp only [CatalogTable.blankNames] at primary unique
  have keyOf : UniqueKey.ofColumns second.columns = UniqueKey.ofColumns first.columns := by
    funext positions
    simp only [UniqueKey.ofColumns_eq, ← List.getElem?_map, collations]
  let indexKey : CatalogOutline → Option UniqueKey := fun outline => match outline with
    | .index definition => if definition.table == position && definition.unique then some definition.uniqueKey else none
    | .table _ | .view | .trigger => none
  rw [Catalog.uniqueKeys_eq, Catalog.uniqueKeys_eq]
  rw [primary, unique, keyOf]
  congr 1
  refine List.filterMap_of_map_eq (g := fun object : CatalogObject => object.entry.outline) (h := indexKey) ?_ same
  intro object
  rcases object with ⟨_, entry⟩
  cases entry <;> rfl

/-- For every database that has unique keys in every table ({name}`Database.KeysUnique`) and every
catalog with the outline of its catalog: the database with that catalog has unique keys. Proof
sketch: a table of the new database has the rows of a table of the old one and the same keys
({name}`Catalog.uniqueKeys_of_outline`). -/
theorem Database.KeysUnique.of_outline {database : Database} (unique : database.KeysUnique) {renamed : Catalog}
    (same : renamed.outline = database.catalog.outline) :
    ({ database with catalog := renamed } : Database).KeysUnique := by
  unfold Database.KeysUnique at unique ⊢
  rw [Database.EveryTable_iff] at unique ⊢
  intro position second found
  obtain ⟨first, present, rows, shapes⟩ := Database.table_of_outline same found
  have kept := unique position first present
  simp only [Table.KeysUnique, rows] at kept ⊢
  rw [Catalog.uniqueKeys_of_outline same position shapes]
  exact kept

end Belay.Sqlite.Model
