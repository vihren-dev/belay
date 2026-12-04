import Belay

set_option doc.verso true
set_option sql.check false
set_option maxRecDepth 8192

/-! The shared orders catalog, its scans and a populated example for the aggregate claims. -/

namespace SelectGroupCases
open Belay.Sqlite
open Belay.Sqlite.Model hiding Database

/-- A table {lit}`orders` whose customer names compare without case ({lit}`NOCASE`), with no rows.
-/
def orders : Database := db! r"
  CREATE TABLE orders (id INTEGER PRIMARY KEY,
    customer TEXT NOT NULL COLLATE NOCASE, amount INTEGER NOT NULL);"

/-- The table of {lit}`orders` in {name}`orders`. -/
def ordersShape : CatalogTable :=
  ((orders.raw.catalog.findTable (name! "orders")).get (by decide +kernel)).2

/-- The rows of {lit}`orders` in a database, in the order of a full scan, as lists of values. -/
def ordersRows (db : Database) : List (List Value) :=
  Resolved.sourceRows { shape := ordersShape, rows := db.raw.rows.getD 0 [] }

/-- The value of a column of a source row, as a resolved column reference reads it. -/
abbrev cell (index : Nat) (row : List Value) : Value :=
  (Resolved.Expr.column index).eval (Resolved.EvalContext.bound []) row

/-- Three orders: two of the customer {lit}`acme`, written {lit}`'acme'` and {lit}`'ACME'`, and
one of {lit}`zeta`. -/
def mixed : Database := db! r"
  CREATE TABLE orders (id INTEGER PRIMARY KEY,
    customer TEXT NOT NULL COLLATE NOCASE, amount INTEGER NOT NULL);
  INSERT INTO orders VALUES (1, 'acme', 10), (2, 'ACME', 5), (3, 'zeta', 7);"

/-- The example adds rows to the orders schema and keeps its catalog. -/
theorem mixed_catalog : mixed.HasCatalog orders := by decide +kernel

/-- For every database with the catalog of {name}`orders`, the catalog has {lit}`orders` at
position 0 with the table {name}`ordersShape`. Proof sketch: the premise fixes the catalog. -/
theorem orders_found (db : Database) (schema : db.HasCatalog orders) :
    db.raw.catalog.findTable (name! "orders") = some (0, ordersShape) := by
  rw [show db.raw.catalog = orders.raw.catalog from schema]
  decide +kernel

/-- For every database with the catalog of {name}`orders` and every environment, the resolution
state of the connection is that of {name}`orders`. Proof sketch: the state reads only the catalog.
-/
theorem orders_state (db : Database) (env : Env) (schema : db.HasCatalog orders) :
    (db.raw.connection env.counters).resolveState = (orders.raw.connection {}).resolveState := by
  simp only [Connection.resolveState, Database.Raw.connection]
  rw [show db.raw.catalog = orders.raw.catalog from schema]

/-- For every database with the catalog of {name}`orders`, the scan of the table at position 0
({name}`Database.scanAt`) is the stored rows of {lit}`orders` ({name}`ordersRows`). Proof sketch:
{name}`Database.table_of_catalog`. -/
theorem orders_scan (db : Database) (schema : db.HasCatalog orders) :
    db.scanAt 0 = ordersRows db :=
  (Database.table_of_catalog schema (shape := ordersShape) (by decide +kernel)).2

end SelectGroupCases
