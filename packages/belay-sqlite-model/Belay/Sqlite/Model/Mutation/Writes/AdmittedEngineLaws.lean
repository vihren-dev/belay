module

public import Belay.Sqlite.Model.Catalog.ParentSchemaLaws
public import Belay.Sqlite.Model.Catalog.TableMutationLaws
public import Belay.Sqlite.Model.Mutation.Ddl.DropColumnCellLaws
public import Belay.Sqlite.Model.Mutation.Writes.LiteralDomain
public import Belay.Sqlite.Model.Mutation.Writes.UpsertExecution
import Belay.Sqlite.Model.Catalog.DropShapeLaws
import Belay.Sqlite.Model.Catalog.StoredCellLaws
import Belay.Sqlite.Model.Mutation.Ddl.DropColumnValidLaws
import Belay.Sqlite.Model.Mutation.Writes.ConstraintCheckLaws
import Belay.Sqlite.Model.Mutation.Writes.WriteReadinessLaws
import all Belay.Sqlite.Model.Mutation.Writes.UpsertExecution

public section

set_option doc.verso true

/-! The facts of an atom that the proofs about the row engine use (ADR 0022, D3, slices 2 and
3). The row engine writes a table in three ways: it deletes rows (a sublist), it replaces a row,
and it appends a row, and the two last write a table that passed {lit}`LiteralData.constraints`.
So an atom that says a fact of each table, from the catalog and the table's position, is kept by
the engine when it has two facts: {lit}`TableFacts`. "Keys unique" and the three atoms of slice 3
("not null", "types fit", "checks hold") have them, so the proofs of the engine are written
once, for any such atom. -/

namespace Belay.Sqlite.Model

/-- The facts of an atom that says a fact of each table of a database from the catalog, the
position and the table. Two facts:
* a table with the same catalog entry and a sublist of the rows of a table that has the fact has
  it (a DELETE stores such a table);
* a table that passes the checks of a write with the unique keys of its position
  ({name}`LiteralData.constraints`) and has distinct rowids ({name}`LiteralData.rowidsDistinct`) has
  the fact (an INSERT and an UPDATE store such a table).

{lit}`keysUniqueFacts` and {lit}`RowLocalAtom.facts` give the instances for the four atoms
of {lit}`Database.Valid` that are constraints. -/
structure TableFacts (fact : Catalog → Nat → Table → Prop) : Prop where
  /-- A table with the entry and a sublist of the rows of a table that has the fact has it. -/
  sublist : ∀ catalog position (table other : Table), fact catalog position table → other.shape = table.shape →
    other.rows.Sublist table.rows → fact catalog position other
  /-- A table that passes the checks of a write with the unique keys of its position, and has
  distinct rowids, has the fact. -/
  constraints : ∀ catalog position (table : Table),
    (LiteralData.constraints (catalog.uniqueKeys position table.shape) table &&
      LiteralData.rowidsDistinct table) = true → fact catalog position table

/-- The facts of a property of databases that the row engine needs to keep it: the engine changes the
rows of one position in two ways. Two facts:
* a DELETE, which keeps a sublist of the rows at a position, keeps the property;
* the write of a table that passes the checks of a write ({name}`LiteralData.constraints` with the unique
  keys of its position, and {name}`LiteralData.rowidsDistinct`), and whose rows are rows of the old table or
  admitted rows ({name}`LiteralData.rowAdmitted`), keeps the property, when the database has a table at
  the position.

{lit}`TableFacts.laws` gives the instance for a fact of each table, and the properties
"rows shaped" and "catalog supported" have their own. -/
structure WriteLaws (invariant : Database → Prop) : Prop where
  /-- For every database with the property, position and function of row lists that returns a
  sublist of every row list: the database after {name}`Database.setRows` at the position with the
  function applied to the rows there has the property. -/
  sublist : ∀ (database : Database) (position : Nat) (change : List Row → List Row), invariant database →
    (∀ rows, (change rows).Sublist rows) → invariant (database.setRows position (change (database.rows.getD position [])))
  /-- For every database with the property, position, table of the database at the position and rows:
  if the table with the rows passes the checks of a write, and each of the rows is a row of the table or
  is admitted ({name}`LiteralData.rowAdmitted` for the entry of the table), the database after
  {name}`Database.setRows` with the rows at the position has the property. Without a table at the
  position, for rows that fail the checks, and for a row that is neither, the law requires nothing. -/
  write : ∀ (database : Database) (position : Nat) (table : Table) (rows : List Row), invariant database →
    database.table position = some table →
    (LiteralData.constraints (database.catalog.uniqueKeys position table.shape) { table with rows } &&
      LiteralData.rowidsDistinct { table with rows }) = true →
    (∀ row ∈ rows, row ∈ table.rows ∨ LiteralData.rowAdmitted table.shape row = true) →
    invariant (database.setRows position rows)

/-- If a table property survives row deletion and holds after checked writes, the
corresponding database invariant satisfies {name}`WriteLaws`. Proof sketch: apply
{name}`Database.Every.change` for deletion and {name}`Database.Every.setRows`
for a checked write. {name}`Database.table_rows_eq` identifies the original rows. -/
theorem TableFacts.laws {fact : Catalog → Nat → Table → Prop} (facts : TableFacts fact) :
    WriteLaws (Database.Every fact) where
  sublist database position change every sub :=
    every.change fun table found => facts.sublist database.catalog position table _ ((database.Every_iff fact).mp every position table found) rfl
      (by rw [Database.table_rows_eq found]; exact sub _)
  write database position table rows every found passed _ :=
    every.setRows found (facts.constraints database.catalog position { table with rows } passed)

namespace LiteralData

/-- For every keys, two tables and rows: if {name}`checkedRow` of the next table succeeds with a
table, that table is the next table and passed {name}`constraints` for the keys. Proof sketch:
{name}`checkedRow` stores its input table after the check. -/
theorem checkedRow_constraints {keys : List UniqueKey} {next stored : Table} {written : Row} {row : Option Row}
    (ok : checkedRow keys next written = .ok (stored, row)) : stored = next ∧ constraints keys next = true := by
  unfold checkedRow at ok
  split at ok
  · rename_i passed
    simp only [Except.ok.injEq, Prod.mk.injEq] at ok
    exact ⟨ok.1.symm, (Bool.and_eq_true _ _ ▸ passed).1⟩
  · simp at ok

/-- For every keys, two tables, row and optional row: if {name}`checkedRow` succeeds, the stored
table is the next table, and the next table passed {name}`constraints` and {name}`rowidsDistinct`.
Proof sketch: {name}`checkedRow` stores its input after the check. -/
theorem checkedRow_passed {keys : List UniqueKey} {next stored : Table} {written : Row} {row : Option Row}
    (ok : checkedRow keys next written = .ok (stored, row)) :
    stored = next ∧ (constraints keys next && rowidsDistinct next) = true := by
  unfold checkedRow at ok
  split at ok
  · rename_i passed
    simp only [Except.ok.injEq, Prod.mk.injEq] at ok
    exact ⟨ok.1.symm, passed⟩
  · simp at ok

end LiteralData

/-- For every supplied mapping, parent-schema compatibility has the row-write laws: removing
rows or storing an admitted row preserves it. The row-admission premise is unnecessary here.
Proof sketch: both row operations retain the catalog, which is the atom's only database input. -/
theorem parentSchemasCompatibleLaws (mapping : ForeignKeyMapping) :
    WriteLaws (Database.ParentSchemasCompatible mapping) where
  sublist _ _ _ holds _ := holds.catalog_eq (Database.setRows_catalog _ _ _)
  write _ _ _ _ holds _ _ _ := holds.catalog_eq (Database.setRows_catalog _ _ _)

/-! The row engine keeps the four row atoms of {lit}`Database.Admitted` (ADR 0022, D3, slice 4, owner
decision M of the status file, finding 16): "rowids in range", "rows wide", "rows stored" and "rows
aliased". The engine stores a table whose rows are rows that were there or rows that
{lit}`LiteralData.rowAdmitted` accepts, and a row that fails the test is not stored, so each atom has the laws
of {lit}`WriteLaws` and {lit}`rowsKeys_holds` and {lit}`dropKeys_holds` apply, for every constructor of a
statement, also with rules. -/

/-- For every {name}`TableAtom` that a table with fresh rows keeps, the atom "every table has it" has the
laws of {name}`WriteLaws`. The hypothesis {lit}`fresh` says: for every table with the atom and rows, each of
which is a row of the table or is admitted for its entry ({name}`LiteralData.rowAdmitted`), the table with
the rows has the atom. Proof sketch: a DELETE stores a sublist, which the atom keeps
({name}`Database.Every.change` with the frame fact); a write stores a table with fresh rows, which
{lit}`fresh` gives ({name}`Database.Every.setRows`). -/
theorem rowAtomLaws {atom : Table → Prop} (frame : TableAtom atom)
    (fresh : ∀ (table : Table) (rows : List Row), atom table →
      (∀ row ∈ rows, row ∈ table.rows ∨ LiteralData.rowAdmitted table.shape row = true) →
      atom { table with rows }) :
    WriteLaws fun database => database.EachTable atom where
  sublist database position change every sub :=
    Database.Every.change (fact := fun _ _ table => atom table) every fun table found =>
      frame.sublist table _ ((Database.EveryTable_iff _ _).mp every position table found) rfl (by rw [Database.table_rows_eq found]; exact sub _)
  write database position table rows every found _ admitted :=
    Database.Every.setRows (fact := fun _ _ table => atom table) every found
      (fresh table rows ((Database.EveryTable_iff _ _).mp every position table found) admitted)

/-- "Rowids in range" has the laws of {name}`WriteLaws`. Proof sketch: {name}`rowAtomLaws`; a fresh row
is a row of the table, or is admitted, and an admitted row has a valid rowid
({name}`LiteralData.rowAdmitted_iff`). -/
theorem rowidsInRangeLaws : WriteLaws Database.RowidsInRange :=
  rowAtomLaws Table.rowidsInRangeAtom fun _ _ inRange fresh =>
    (Table.rowidsInRange_iff_forall _).mpr fun row member =>
      (fresh row member).elim ((Table.rowidsInRange_iff_forall _).mp inRange row)
        fun admitted => ((LiteralData.rowAdmitted_iff _ _).mp admitted).1

/-- "Rows wide" has the laws of {name}`WriteLaws`. Proof sketch: {name}`rowAtomLaws`; an admitted row has
one cell for each column ({name}`LiteralData.rowAdmitted_iff`). -/
theorem rowsWideLaws : WriteLaws Database.RowsWide :=
  rowAtomLaws Table.rowsWideAtom fun _ _ wide fresh =>
    (Table.rowsWide_iff_forall _).mpr fun row member =>
      (fresh row member).elim ((Table.rowsWide_iff_forall _).mp wide row)
        fun admitted => ((LiteralData.rowAdmitted_iff _ _).mp admitted).2.1

/-- "Rows stored" has the laws of {name}`WriteLaws`. Proof sketch: {name}`rowAtomLaws`; an admitted row is
stored for the columns ({name}`LiteralData.rowAdmitted_iff`). -/
theorem rowsStoredLaws : WriteLaws Database.RowsStored :=
  rowAtomLaws Table.rowsStoredAtom fun _ _ stored fresh =>
    (Table.RowsStored_iff_forall _).mpr fun row member =>
      (fresh row member).elim ((Table.RowsStored_iff_forall _).mp stored row)
        fun admitted => ((LiteralData.rowAdmitted_iff _ _).mp admitted).2.2.1

/-- "Rows aliased" has the laws of {name}`WriteLaws`. Proof sketch: {name}`rowAtomLaws`; an admitted row
is aliased for the alias of the entry ({name}`LiteralData.rowAdmitted_iff`). -/
theorem rowsAliasedLaws : WriteLaws Database.RowsAliased :=
  rowAtomLaws Table.rowsAliasedAtom fun _ _ aliased fresh =>
    (Table.RowsAliased_iff_forall _).mpr fun row member =>
      (fresh row member).elim ((Table.RowsAliased_iff_forall _).mp aliased row)
        fun admitted => ((LiteralData.rowAdmitted_iff _ _).mp admitted).2.2.2

/-! The row engine keeps three atoms of {lit}`Database.Admitted` (ADR 0022, D3, slice 4): "rowids
distinct", "rows shaped" and "catalog supported". Each has the laws of {lit}`WriteLaws`, so
{lit}`rowsKeys_holds` and {lit}`dropKeys_holds` apply. The row engine passes the checks of a write
({lit}`LiteralData.constraints` and {lit}`LiteralData.rowidsDistinct`) before it stores a table, and
it writes only to positions that have a table, except for a DELETE, which stores a sublist. For "rowids in range", "rows wide", "rows stored" and "rows aliased", {name}`rowAtomLaws`
uses that the engine writes only rows accepted by {lit}`LiteralData.rowAdmitted`, or rows that were there. -/

/-- "Rowids distinct" has the facts of {name}`TableFacts`. Proof sketch: a sublist keeps the rowids
distinct ({name}`Table.RowidsDistinct.frame`); a table that passed the check of a write passed
{name}`LiteralData.rowidsDistinct` ({name}`passed_rowidsDistinct`). -/
theorem rowidsDistinctFacts : TableFacts fun _ _ table => Table.RowidsDistinct table where
  sublist _ _ _ _ distinct same sub := Table.rowidsDistinctAtom.sublist _ _ distinct same sub
  constraints _ _ _ passed := passed_rowidsDistinct passed

/-- "Rows shaped" has the laws of {name}`WriteLaws`. Proof sketch: a write at a position with a table is
{name}`Database.RowsShaped.setRows`. A DELETE at a position without a table stores a sublist of an empty
row list, which is the database ({name}`Database.setRows_nil_of_getD`). -/
theorem rowsShapedLaws : WriteLaws Database.RowsShaped where
  sublist database position change shaped sub := by
    cases found : database.table position with
    | some table => exact shaped.setRows found _
    | none =>
      have absent : database.catalog.tableAt position = none := by simpa [Database.table_eq] using found
      have empty := ((Database.RowsShaped_iff _).mp shaped).2 position absent
      have changed : change (database.rows.getD position []) = [] := by
        rw [empty]
        exact List.sublist_nil.mp (sub [])
      rw [changed, Database.setRows_nil_of_getD empty]
      exact shaped
  write database position table rows shaped found _ _ := shaped.setRows found rows

/-- For every limits, "the catalog is valid under the limits" has the laws of {name}`WriteLaws`. Proof
sketch: {name}`Database.setRows` keeps the catalog. -/
theorem catalogSupportedLaws (limits : Limits) : WriteLaws fun database => database.catalog.Valid limits where
  sublist _ _ _ valid _ := by simpa only [Database.setRows_catalog] using valid
  write _ _ _ _ valid _ _ _ := by simpa only [Database.setRows_catalog] using valid

/-- Every profile's admission fact is closed under row deletion and checked admitted writes.
Use this with the row-engine preservation laws when all admission atoms are required.
Proof sketch: combine the existing laws for catalog support, row shape, distinct and bounded
rowids, row width, stored values and rowid aliases. -/
theorem admittedWriteLaws (profile : Profile) : WriteLaws (Database.Admitted profile) where
  sublist database position change facts sub :=
    ⟨(catalogSupportedLaws profile.limits).sublist database position change facts.catalogSupported sub,
     rowsShapedLaws.sublist database position change facts.rowsShaped sub,
     rowidsDistinctFacts.laws.sublist database position change facts.rowidsDistinct sub,
     rowidsInRangeLaws.sublist database position change facts.rowidsInRange sub,
     rowsWideLaws.sublist database position change facts.rowsWide sub,
     rowsStoredLaws.sublist database position change facts.rowsStored sub,
     rowsAliasedLaws.sublist database position change facts.rowsAliased sub⟩
  write database position table rows facts found checked admitted :=
    ⟨(catalogSupportedLaws profile.limits).write database position table rows facts.catalogSupported found checked admitted,
     rowsShapedLaws.write database position table rows facts.rowsShaped found checked admitted,
     rowidsDistinctFacts.laws.write database position table rows facts.rowidsDistinct found checked admitted,
     rowidsInRangeLaws.write database position table rows facts.rowidsInRange found checked admitted,
     rowsWideLaws.write database position table rows facts.rowsWide found checked admitted,
     rowsStoredLaws.write database position table rows facts.rowsStored found checked admitted,
     rowsAliasedLaws.write database position table rows facts.rowsAliased found checked admitted⟩

/-- For any two database properties closed under deletion and checked writes, their
conjunction has the same closure. Proof sketch: apply each supplied law to its conjunct. -/
theorem WriteLaws.and {first second : Database → Prop} (left : WriteLaws first) (right : WriteLaws second) :
    WriteLaws (fun database => first database ∧ second database) where
  sublist database position change facts sub :=
    ⟨left.sublist database position change facts.1 sub, right.sublist database position change facts.2 sub⟩
  write database position table rows facts found checked admitted :=
    ⟨left.write database position table rows facts.1 found checked admitted,
     right.write database position table rows facts.2 found checked admitted⟩

end Belay.Sqlite.Model
