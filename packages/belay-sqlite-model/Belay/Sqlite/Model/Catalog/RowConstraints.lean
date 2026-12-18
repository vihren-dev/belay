module

public import Belay.Sqlite.Model.Catalog.Database
import Belay.Sqlite.Model.Catalog.StrictTypeChecks
public import Belay.Sqlite.Model.Catalog.DatabaseFacts

public section

set_option doc.verso true

/-! Column constraints that can be checked without evaluating SQL expressions. -/

namespace Belay.Sqlite.Model

/-- For the given table: in every row, at every position at which both a column and a cell
exist, a column with NOT NULL holds no NULL. Positions without a column or a cell impose
nothing; {name}`Table.RowsWide` excludes them. A table without rows satisfies it. -/
def Table.NotNull (table : Table) : Prop :=
  ∀ row ∈ table.rows, ∀ (position : Nat) (column : CatalogColumn) (value : Value),
    table.shape.columns[position]? = some column → row.values[position]? = some value →
    column.notNull = true → value ≠ .null

/-- For the given table: in every row, at every position at which both a column and a cell
exist, the cell fits the column's {lit}`STRICT` type when the column has one
({name}`StrictType.fits`). A column without a strict type takes every value, and a table
without rows satisfies it. -/
def Table.TypesFit (table : Table) : Prop :=
  ∀ row ∈ table.rows, ∀ (position : Nat) (column : CatalogColumn) (value : Value),
    table.shape.columns[position]? = some column → row.values[position]? = some value →
    column.strictType.all (·.fits value) = true

/-- For the given database: every table satisfies {name}`Table.NotNull`. -/
-- The public Decidable instance must reduce this predicate to EveryTable without a proof cast.
@[expose] def Database.NotNull (database : Database) : Prop := database.EveryTable fun _ table => table.NotNull

/-- For the given database: every table satisfies {name}`Table.TypesFit`. -/
-- The public Decidable instance must reduce this predicate to EveryTable without a proof cast.
@[expose] def Database.TypesFit (database : Database) : Prop := database.EveryTable fun _ table => table.TypesFit

end Belay.Sqlite.Model
