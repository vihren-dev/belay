module

public import Belay.Sqlite.Model.Mutation.Ddl.CatalogChanges
public import Belay.Sqlite.Model.Mutation.Ddl.DropColumnCellLaws
public import Belay.Sqlite.Model.Mutation.Writes.LiteralDomain
import Belay.Sqlite.Model.Catalog.StoredCellLaws
import Belay.Sqlite.Model.Catalog.TableMutationLaws
import Belay.Sqlite.Model.Mutation.Ddl.DropColumnDatabaseLaws
import Belay.Sqlite.Model.Mutation.Ddl.OutlineDatabaseLaws
import Belay.Sqlite.Model.Resolution.Ddl.ColumnDropKeyLaws
import Belay.Sqlite.Model.Resolution.Ddl.ColumnDropShapeLaws
import all Belay.Sqlite.Model.Mutation.Ddl.CatalogChanges
import all Belay.Sqlite.Model.Mutation.Ddl.DropColumnCellLaws
import all Belay.Sqlite.Model.Mutation.Writes.LiteralDomain

public section

set_option doc.verso true

/-! The facts of an admitted and of a valid database after ALTER TABLE DROP COLUMN (ADR 0019, D4, ADR 0022, D3).
When the model runs the drop ({lit}`Database.runsDropColumn`), the database that {lit}`step` stores has every fact
about the rows that the database before it had. Each fact first holds for the database with the catalog after the
drop ({lit}`Database.EveryTable.dropColumn`), and then passes to the catalog of the statement, which has the same
outline ({lit}`Database.EveryTable.of_outline`). The catalog of the statement is supported by the resolver, and the
foreign-key facts are in separate files. -/

namespace Belay.Sqlite.Model

/-- For every database that the model drops a column of, and every table at the position: the table has the shape
of the catalog at the position. Proof sketch: the definition of {name}`Database.table`. -/
theorem Database.table_shape {database : Database} {position : Nat} {shape : CatalogTable} {table : Table}
    (found : database.catalog.tableAt position = some shape) (present : database.table position = some table) :
    table.shape = shape := by
  rw [Database.table_eq] at present
  rw [found] at present
  cases present
  rfl

/-- For every database that has {name}`Database.RowidsDistinct` and every drop that the model runs: the database
after the drop has it. Proof sketch: the drop keeps the rowids ({name}`Table.RowidsDistinct.dropColumn`). -/
theorem Database.RowidsDistinct.dropColumn {database : Database} {position index : Nat} {stored : Catalog}
    (holds : database.RowidsDistinct) (runs : database.runsDropColumn position index stored = true) :
    (database.dropColumn position index stored).RowidsDistinct := by
  obtain ⟨⟨shape, found, _, _⟩, same, _⟩ := Database.runsDropColumn_spec runs
  rw [Database.RowidsDistinct_iff] at holds
  exact Database.RowidsDistinct.of_outline
    ((Database.RowidsDistinct_iff _).mpr (Database.EveryTable.dropColumn found holds (fun _ _ _ kept => kept)
      (fun _ _ distinct => Table.RowidsDistinct.dropColumn distinct index))) same

/-- For every database that has {name}`Database.RowidsInRange` and every drop that the model runs: the database
after the drop has it. Proof sketch: the drop keeps the rowids ({name}`Table.RowidsInRange.dropColumn`). -/
theorem Database.RowidsInRange.dropColumn {database : Database} {position index : Nat} {stored : Catalog}
    (holds : database.RowidsInRange) (runs : database.runsDropColumn position index stored = true) :
    (database.dropColumn position index stored).RowidsInRange := by
  obtain ⟨⟨shape, found, _, _⟩, same, _⟩ := Database.runsDropColumn_spec runs
  rw [Database.RowidsInRange_iff] at holds
  exact Database.RowidsInRange.of_outline
    ((Database.RowidsInRange_iff _).mpr (Database.EveryTable.dropColumn found holds (fun _ _ _ kept => kept)
      (fun _ _ inRange => Table.RowidsInRange.dropColumn inRange index))) same

/-- For every database that has {name}`Database.RowsWide` and every drop that the model runs: the database after
the drop has it. Proof sketch: a row and the columns each lose one place ({name}`Table.RowsWide.dropColumn`). -/
theorem Database.RowsWide.dropColumn {database : Database} {position index : Nat} {stored : Catalog}
    (holds : database.RowsWide) (runs : database.runsDropColumn position index stored = true) :
    (database.dropColumn position index stored).RowsWide := by
  obtain ⟨⟨shape, found, clean, _⟩, same, _⟩ := Database.runsDropColumn_spec runs
  rw [Database.RowsWide_iff] at holds
  exact Database.RowsWide.of_outline
    ((Database.RowsWide_iff _).mpr (Database.EveryTable.dropColumn found holds (fun _ _ _ kept => kept)
      (fun table present wide => Table.RowsWide.dropColumn wide
        (by rw [Database.table_shape found present]; exact clean.inside)))) same

/-- For every database that has {name}`Database.RowsStored` and every drop that the model runs: the database after
the drop has it. Proof sketch: {name}`Table.RowsStored.dropColumn`. -/
theorem Database.RowsStored.dropColumn {database : Database} {position index : Nat} {stored : Catalog}
    (holds : database.RowsStored) (runs : database.runsDropColumn position index stored = true) :
    (database.dropColumn position index stored).RowsStored := by
  obtain ⟨⟨shape, found, _, _⟩, same, _⟩ := Database.runsDropColumn_spec runs
  rw [Database.RowsStored_iff] at holds
  exact Database.RowsStored.of_outline
    ((Database.RowsStored_iff _).mpr (Database.EveryTable.dropColumn found holds (fun _ _ _ kept => kept)
      (fun _ _ stored => Table.RowsStored.dropColumn stored index))) same

/-- For every database that has {name}`Database.RowsAliased` and every drop that the model runs: the database after
the drop has it. Proof sketch: the column is not the rowid alias ({name}`CatalogTable.DropsCleanly`), so
{name}`Table.RowsAliased.dropColumn` applies. -/
theorem Database.RowsAliased.dropColumn {database : Database} {position index : Nat} {stored : Catalog}
    (holds : database.RowsAliased) (runs : database.runsDropColumn position index stored = true) :
    (database.dropColumn position index stored).RowsAliased := by
  obtain ⟨⟨shape, found, clean, _⟩, same, _⟩ := Database.runsDropColumn_spec runs
  rw [Database.RowsAliased_iff] at holds
  exact Database.RowsAliased.of_outline
    ((Database.RowsAliased_iff _).mpr (Database.EveryTable.dropColumn found holds (fun _ _ _ kept => kept)
      (fun table present aliased => Table.RowsAliased.dropColumn aliased
        (by rw [Database.table_shape found present]; exact clean.alias)))) same

/-- For every database that has {name}`Database.NotNull` and every drop that the model runs: the database after
the drop has it. Proof sketch: {name}`Table.NotNull.dropColumn`. -/
theorem Database.NotNull.dropColumn {database : Database} {position index : Nat} {stored : Catalog}
    (holds : database.NotNull) (runs : database.runsDropColumn position index stored = true) :
    (database.dropColumn position index stored).NotNull := by
  obtain ⟨⟨shape, found, _, _⟩, same, _⟩ := Database.runsDropColumn_spec runs
  rw [Database.NotNull_iff] at holds ⊢
  exact Database.EveryTable.of_outline (fun _ _ _ rows shapes holds => holds.of_blankNames rows shapes)
    (Database.EveryTable.dropColumn found holds (fun _ _ _ kept => kept)
      (fun _ _ notNull => Table.NotNull.dropColumn notNull index)) same

/-! The remaining facts of a valid database after ALTER TABLE DROP COLUMN (ADR 0019, D4, ADR 0022, D3): the rows
stay shaped to the catalog, the STRICT types and CHECK constraints hold, and no two rows break a unique key.
The remaining admitted-row and unique-key facts follow below. -/

/-- For every shaped database and every drop that the model runs: the database after the drop is shaped
({name}`Database.RowsShaped`). Proof sketch: the rows have as many entries as the catalog has objects; a position
without a table in the catalog of the statement is one without a table before the drop, where the rows are empty
({name}`Catalog.tableAt_of_outline`, {name}`Catalog.tableAt_dropColumn_same`, {name}`rows_modify_getD`). -/
theorem Database.RowsShaped.dropColumn {database : Database} {position index : Nat} {stored : Catalog}
    (shaped : database.RowsShaped) (runs : database.runsDropColumn position index stored = true) :
    (database.dropColumn position index stored).RowsShaped := by
  obtain ⟨⟨shape, found, _, _⟩, same, _⟩ := Database.runsDropColumn_spec runs
  rw [Database.RowsShaped_iff] at shaped ⊢
  refine ⟨?_, fun other absent => ?_⟩
  · simp only [Database.dropColumn, List.length_modify]
    rw [Catalog.length_of_outline same, Catalog.length_dropColumn]
    exact shaped.1
  · have shapes := Catalog.tableAt_of_outline same other
    have absent : stored.tableAt other = none := absent
    rw [absent] at shapes
    by_cases here : position = other
    · subst here
      simp [Catalog.tableAt_dropColumn_same found] at shapes
    · have before : database.catalog.tableAt other = none := by
        rw [← Catalog.tableAt_dropColumn_other database.catalog index (Ne.symm here)]
        cases hd : (database.catalog.dropColumn position index).tableAt other with
        | none => rfl
        | some table => simp [hd] at shapes
      simp only [Database.dropColumn]
      rw [rows_modify_getD _ _ _ _ rfl]
      have empty := shaped.2 other before
      simp only [here, ↓reduceIte]
      exact empty

/-- For every database that has {name}`Database.TypesFit` and every drop that the model runs: the database after the
drop has it. Proof sketch: {name}`Table.TypesFit.dropColumn`. -/
theorem Database.TypesFit.dropColumn {database : Database} {position index : Nat} {stored : Catalog}
    (holds : database.TypesFit) (runs : database.runsDropColumn position index stored = true) :
    (database.dropColumn position index stored).TypesFit := by
  obtain ⟨⟨shape, found, _, _⟩, same, _⟩ := Database.runsDropColumn_spec runs
  rw [Database.TypesFit_iff] at holds ⊢
  exact Database.EveryTable.of_outline (fun _ _ _ rows shapes holds => holds.of_blankNames rows shapes)
    (Database.EveryTable.dropColumn found holds (fun _ _ _ kept => kept)
      (fun _ _ fits => Table.TypesFit.dropColumn fits index)) same

/-- For every database that has {name}`Database.ChecksHold` and every drop that the model runs: the database after
the drop has it. Proof sketch: the CHECK constraints that stay read no dropped cell, so
{name}`Table.ChecksHold.dropColumn` applies. -/
theorem Database.ChecksHold.dropColumn {database : Database} {position index : Nat} {stored : Catalog}
    (holds : database.ChecksHold) (runs : database.runsDropColumn position index stored = true) :
    (database.dropColumn position index stored).ChecksHold := by
  obtain ⟨⟨shape, found, clean, _⟩, same, _⟩ := Database.runsDropColumn_spec runs
  exact Database.EveryTable.of_outline (fun _ _ _ rows shapes holds => holds.of_blankNames rows shapes)
    (Database.EveryTable.dropColumn found holds (fun _ _ _ kept => kept)
      (fun table present checks => Table.ChecksHold.dropColumn checks
        (by rw [Database.table_shape found present]; exact clean))) same

/-- For every database that has {name}`Database.KeysUnique` and every drop that the model runs: the database after the
drop has it. Proof sketch: the unique keys of the table after the drop are the keys before it, changed by the drop
({name}`Catalog.uniqueKeys_dropColumn_same`), and none of them reads the column
({name}`Catalog.uniqueKeys_free`), so {name}`Table.KeysUnique.dropColumn` applies; the keys of every other table are
those before ({name}`Catalog.uniqueKeys_dropColumn_other`); the catalog of the statement has the outline of the
catalog after the drop ({name}`Database.KeysUnique.of_outline`). -/
theorem Database.KeysUnique.dropColumn {database : Database} {position index : Nat} {stored : Catalog}
    (holds : database.KeysUnique) (runs : database.runsDropColumn position index stored = true) :
    (database.dropColumn position index stored).KeysUnique := by
  obtain ⟨⟨shape, found, clean, indexes⟩, same, _⟩ := Database.runsDropColumn_spec runs
  exact Database.KeysUnique.of_outline
    (database := database.dropColumn position index (database.catalog.dropColumn position index))
    (Database.EveryTable.dropColumn (index := index) (fact' := fun other table =>
        table.KeysUnique ((database.catalog.dropColumn position index).uniqueKeys other table.shape)) found holds
      (fun other table different kept => by
        rw [Catalog.uniqueKeys_dropColumn_other database.catalog index table.shape different]
        exact kept)
      (fun table present kept => by
        have shaped := Database.table_shape found present
        subst shaped
        have clean := clean
        simp only [Table.dropColumn]
        rw [Catalog.uniqueKeys_dropColumn_same database.catalog clean]
        exact Table.KeysUnique.dropColumn kept index (Catalog.uniqueKeys_free clean indexes))) same

/-! The rowid, width, storage and alias properties satisfy the table contract
for empty tables, deletions, renames and column drops (ADR 0022, D3). -/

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
