module

public import Belay.Sqlite.Model.Resolution.Ddl.ReadDefaults
public import Belay.Sqlite.Model.Resolution.Ddl.ResolveAddColumn
public import Belay.Sqlite.Model.Query.Calm.RowChecks
public import Belay.Sqlite.Model.Catalog.Database

public section

set_option doc.verso true

namespace Belay.Sqlite.Model

/-- The condition of ADD COLUMN for "types fit", for the given column: if the target holds a table
with rows, the stored default of the column fits its strict type ({name}`strictDefaultFits`).
Without it a STRICT table gets a cell of the wrong type. A resolver fact: the resolver refuses such
a column ({lit}`add-column-strict-type`). -/
def Database.StrictDefaultFitsAt (database : Database) (target : Nat) (column : CatalogColumn) : Prop :=
  ∀ table, database.table target = some table → table.rows ≠ [] → strictDefaultFits column = true

/-- What a successful ADD COLUMN of the column with the default value gives on the table: the
table has no rows, or the default is the read default of the column
({name}`readDefaultValue`), a NOT NULL column has a default other than NULL, and every row with the
default appended passes each CHECK of the new column. -/
def AddedCell (table : Table) (column : CatalogColumn) (value : Value) : Prop :=
  table.rows = [] ∨ (readDefaultValue column = .ok value ∧ (column.notNull = true → value ≠ .null) ∧
    ∀ row ∈ table.rows, ∀ check ∈ column.checks,
      LiteralData.checkHolds { row with values := row.values ++ [value] } check = true)

/-- For every database, target and column: if the default of the column fits its strict type
({name}`strictDefaultFits`), the database meets {name}`Database.StrictDefaultFitsAt` for the column.
That condition says: if the target holds a table with rows, the default of the column fits its strict
type. It requires nothing when the target holds no table or a table without rows. Proof sketch: the
conclusion of the condition is the assumption, whatever the table and its rows are. -/
theorem Database.strictDefaultFitsAt_of_fits {database : Database} {target : Nat} {column : CatalogColumn}
    (fits : strictDefaultFits column = true) : database.StrictDefaultFitsAt target column :=
  fun _ _ _ => fits

/-- The added cell is admissible on an empty table or when the default meets the
column constraints. Proof sketch: unfold the two alternatives. -/
theorem addedCell_iff (table : Table) (column : CatalogColumn) (value : Value) :
    AddedCell table column value ↔
  table.rows = [] ∨ (readDefaultValue column = .ok value ∧ (column.notNull = true → value ≠ .null) ∧
    ∀ row ∈ table.rows, ∀ check ∈ column.checks,
      LiteralData.checkHolds { row with values := row.values ++ [value] } check = true) := by rfl

end Belay.Sqlite.Model
