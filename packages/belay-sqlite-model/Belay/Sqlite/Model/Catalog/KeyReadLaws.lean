module

public import Belay.Sqlite.Model.Catalog.DatabaseKeys
public import Belay.Sqlite.Model.Catalog.DatabaseFacts
import all Belay.Sqlite.Model.Catalog.DatabaseKeys
public import Belay.Sqlite.Model.Catalog.Database
public import Belay.Sqlite.Model.Catalog.Catalog
import all Belay.Sqlite.Model.Catalog.Catalog
import all Belay.Sqlite.Model.Catalog.Keys

public section

set_option doc.verso true

namespace Belay.Sqlite.Model

/-- A write checks the unique keys of the target position and its table shape.
Proof sketch: Expand the database key lookup to its catalog lookup. -/
theorem Database.keys_eq (database : Database) (position : Nat) (table : Table) :
    database.keys position table = database.catalog.uniqueKeys position table.shape := by rfl

/-- Whether a key term reads only columns below the width: a column below the width, or an
expression that reads only such columns ({name}`Resolved.Expr.readsBelow`). -/
def KeyTerm.readsBelow (width : Nat) : KeyTerm → Bool
  | .column position => decide (position < width)
  | .expression value => value.readsBelow width

/-- Whether a unique key reads only columns below the width: each term
({name}`KeyTerm.readsBelow`), and the filter when it has one. -/
def UniqueKey.readsBelow (width : Nat) (key : UniqueKey) : Bool :=
  key.terms.all (·.term.readsBelow width) && key.filter.all (·.readsBelow width)

/-- The condition of ADD COLUMN at the position for the given database: if the position holds a
table, both hold:
* each row of the table has one cell for each column ({name}`Table.RowsWide`);
* each unique key of the position ({name}`Database.keys`) reads only columns below the width of
  the table ({name}`UniqueKey.readsBelow`).

A position without a table requires nothing. The first is an atom of {lit}`Database.Admitted`,
and the keys of a supported catalog ({name}`CatalogIndex.supported`, {name}`supportedKey`) read
only columns below the width. This file does not prove either fact.
{lit}`Database.addColumnCondition_of_admitted` (file {lit}`AddColumnFromValid`) proves the
condition for every admitted database. -/
def Database.AddColumnCondition (database : Database) (target : Nat) : Prop :=
  ∀ table, database.table target = some table →
    table.RowsWide ∧ ∀ key ∈ database.keys target table, key.readsBelow table.shape.columns.length = true

/-- For every catalog, position, table entry and column: if each unique key of the position for
the entry reads only columns below its width ({name}`UniqueKey.readsBelow`), the unique keys of
the position for the entry with the column appended are the same. Proof sketch: a key of the
primary key or of a UNIQUE constraint reads only its columns, which are below the width, so each
keeps its collation ({name}`UniqueKey.ofColumns`); the indexes do not read the entry. -/
theorem Catalog.uniqueKeys_appendColumn (catalog : Catalog) (position : Nat) (shape : CatalogTable)
    (column : CatalogColumn)
    (below : ∀ key ∈ catalog.uniqueKeys position shape, key.readsBelow shape.columns.length = true) :
    catalog.uniqueKeys position { shape with columns := shape.columns ++ [column] } = catalog.uniqueKeys position shape := by
  unfold Catalog.uniqueKeys at below ⊢
  congr 1
  apply List.map_congr_left
  intro positions member
  have reads := below _ (List.mem_append_left _ (List.mem_map_of_mem member))
  simp only [UniqueKey.ofColumns, UniqueKey.readsBelow, List.all_map, List.all_eq_true, Function.comp,
    KeyTerm.readsBelow, decide_eq_true_eq, Option.all_none, Bool.and_true] at reads
  simp only [UniqueKey.ofColumns, UniqueKey.mk.injEq, and_true]
  apply List.map_congr_left
  intro place inside
  rw [List.getElem?_append_left (reads place inside)]

/-- For every width and term, a direct reference must be below the width and an
expression must read only those columns. Proof sketch: inspect the term. -/
theorem KeyTerm.readsBelow_eq (width : Nat) (term : KeyTerm) :
    term.readsBelow width = match term with
      | .column position => decide (position < width)
      | .expression value => value.readsBelow width := by cases term <;> rfl

/-- For every width and key, test the terms and the optional filter separately.
Proof sketch: unfold the two tests. -/
theorem UniqueKey.readsBelow_eq (width : Nat) (key : UniqueKey) :
    key.readsBelow width =
      (key.terms.all (·.term.readsBelow width) && key.filter.all (·.readsBelow width)) := by rfl

/-- At every table satisfying the ADD COLUMN condition, stored rows have the
declared width and every current key reads within it. Proof sketch: specialize
the condition and unfold the database key lookup. -/
theorem Database.AddColumnCondition.at_table {database : Database} {target : Nat}
    (condition : database.AddColumnCondition target) {table : Table}
    (found : database.table target = some table) :
    table.RowsWide ∧ ∀ key ∈ database.catalog.uniqueKeys target table.shape,
      key.readsBelow table.shape.columns.length = true := by
  exact condition table found

end Belay.Sqlite.Model
