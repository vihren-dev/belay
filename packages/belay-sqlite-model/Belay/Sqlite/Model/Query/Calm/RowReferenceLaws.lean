module

import Belay.Sqlite.Model.Catalog.DatabaseFactChecksLaws
import Belay.Sqlite.Model.Catalog.DatabaseFactsLaws
public import Belay.Sqlite.Model.Query.Calm.ForeignKeySatisfied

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

end Belay.Sqlite.Model
