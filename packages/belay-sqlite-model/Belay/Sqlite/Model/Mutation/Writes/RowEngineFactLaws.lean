module

public import Belay.Sqlite.Model.Catalog.ParentSchemaLaws
import Belay.Sqlite.Model.Catalog.ParentSchemaFrameLaws
import Belay.Sqlite.Model.Catalog.StoredCellLaws

public import Belay.Sqlite.Model.Mutation.Writes.Upsert
public import Belay.Sqlite.Model.Mutation.Writes.LiteralData
public import Belay.Sqlite.Model.Mutation.Writes.LiteralAdmittedRow
public import Belay.Sqlite.Model.Catalog.EveryTableLaws
import all Belay.Sqlite.Model.Mutation.Writes.Upsert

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

end Belay.Sqlite.Model
