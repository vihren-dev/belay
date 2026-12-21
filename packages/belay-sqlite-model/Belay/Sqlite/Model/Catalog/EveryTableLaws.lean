module
import Belay.Sqlite.Model.Catalog.DropKeyLaws

import Belay.Sqlite.Model.Catalog.RowConstraints -- shake: keep (Verso reference to Table.NotNull)

public import Belay.Sqlite.Model.Catalog.DatabaseFacts
import all Belay.Sqlite.Model.Catalog.DatabaseFacts
import all Belay.Sqlite.Model.Catalog.Database
import Belay.Sqlite.Model.Catalog.TableChangesLaws

public section

set_option doc.verso true

/-! Preserving a catalog-dependent property of every table when replacing one list of rows. -/

namespace Belay.Sqlite.Model

/-- For the given fact of a table and database: every table of the database has the fact, with
the catalog of the database. -/
abbrev Database.Every (fact : Catalog → Nat → Table → Prop) (database : Database) : Prop :=
  database.EveryTable fun position table => fact database.catalog position table

/-- For every fact, database, position, table and rows: if every table of the database has the
fact, the database has the table at the position, and the table with the rows has the fact over
the catalog, then every table of the database after {name}`Database.setRows` with the rows at
the position has it. Proof sketch: the catalog does not change; at the position the table has the
new rows ({name}`Database.table_setRows`), or, for a position past the end of the row lists, the
database does not change; at every other position the table is the same
({name}`Database.table_setRows_other`). -/
theorem Database.Every.setRows {fact : Catalog → Nat → Table → Prop} {database : Database}
    (every : database.Every fact) {target : Nat} {table : Table} (found : database.table target = some table)
    {rows : List Row} (stored : fact database.catalog target { table with rows }) :
    (database.setRows target rows).Every fact := by
  intro position other present
  by_cases same : position = target
  · subst same
    by_cases aligned : position < database.rows.length
    · rw [Database.table_setRows rows found aligned, Option.some.injEq] at present
      subst present
      exact stored
    · have unchanged : database.setRows position rows = database := by
        simp only [Database.setRows, List.set_eq_of_length_le (Nat.le_of_not_lt aligned)]
      rw [unchanged] at present ⊢
      exact every position other present
  · rw [Database.table_setRows_other database rows same] at present
    exact every position other present

/-- For every database and position: if the database has a table at the position, its rows are the
rows of the database there. Proof sketch: the definition of {name}`Database.table`. -/
theorem Database.table_rows_eq {database : Database} {position : Nat} {table : Table}
    (found : database.table position = some table) : table.rows = database.rows.getD position [] := by
  obtain ⟨_, _, same⟩ := Option.map_eq_some_iff.mp found
  rw [← same]

/-- For every fact, database, position and change of rows: if every table of the database has the fact,
and the table at the position (when there is one) with the changed rows has the fact for the position,
then every table of the database after {name}`Database.setRows` with the changed rows has it. A position
without a table requires nothing. Proof sketch: {name}`Database.Every.setRows` at the table; without a
table, every table of the database is the same ({name}`Database.table_setRows_other`). -/
theorem Database.Every.change {fact : Catalog → Nat → Table → Prop} {database : Database}
    (every : database.Every fact) {position : Nat} {change : List Row → List Row}
    (stored : ∀ table, database.table position = some table →
      fact database.catalog position { table with rows := change (database.rows.getD position []) }) :
    (database.setRows position (change (database.rows.getD position []))).Every fact := by
  cases found : database.table position with
  | some table => exact every.setRows found (stored table found)
  | none =>
    intro other table present
    by_cases same : other = position
    · subst same
      simp [Database.table, Database.setRows] at found present
      simp_all
    · rw [Database.table_setRows_other _ _ same] at present
      exact every other table present

/-- For every fact and database, the fact holds throughout the database exactly
when each table lookup supplies a table with that fact for this catalog and position.
Proof sketch: unfold the two table quantifiers. -/
theorem Database.Every_iff (database : Database) (fact : Catalog → Nat → Table → Prop) :
    database.Every fact ↔ ∀ position table, database.table position = some table →
      fact database.catalog position table := Iff.rfl

/-- For every database, position and row list, replacing the stored rows updates
that position alone, with no change beyond the end. Proof sketch: unfold the update. -/
theorem Database.setRows_eq (database : Database) (position : Nat) (rows : List Row) :
    database.setRows position rows = { database with rows := database.rows.set position rows } := by rfl

/-- For the given property of a table and database: the property holds for every table of the
database. For {name}`Table.NotNull` this is {name}`Database.NotNull`, and other table properties use the same quantification. -/
abbrev Database.EachTable (database : Database) (atom : Table → Prop) : Prop :=
  database.EveryTable fun _ table => atom table

/-- For every atom, database, position, table and rows: if every table of the database has the
atom, the database has the table at the position, and the table with the rows has the atom, then
every table of the database after {name}`Database.setRows` with the rows at the position has it.
Proof sketch: {name}`Database.Every.setRows` with a fact that ignores catalog and position.
Its out-of-range case needs no assumption about the number of row lists. -/
theorem Database.EachTable.setRows {atom : Table → Prop} {database : Database} (every : database.EachTable atom)
    {target : Nat} {table : Table} (found : database.table target = some table) {rows : List Row}
    (stored : atom { table with rows }) : (database.setRows target rows).EachTable atom :=
  Database.Every.setRows (fact := fun _ _ table => atom table) every found stored

/-- For every atom, database and positions: if every table of the database has the atom, every
table of the database after {name}`Database.drop` has it. Proof sketch: a table after the drop is
a table of the database ({name}`Database.table_drop_cases`). -/
theorem Database.EachTable.drop {atom : Table → Prop} {database : Database} (every : database.EachTable atom)
    (positions : List Nat) : (database.drop positions).EachTable atom := by
  intro position table present
  obtain ⟨old, _, _, found⟩ := Database.table_drop_cases present
  exact every old table found

end Belay.Sqlite.Model
