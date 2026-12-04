import SelectGroupCases

set_option doc.verso true
set_option sql.check false
set_option maxRecDepth 8192

/-! Acceptance cases of the aggregate rules of ADR 0027 for {lit}`count`: A08, {lit}`count(*)`
without {lit}`GROUP BY` gives one row with the number of stored rows, also 0 for an empty table,
and a grouped query over an empty table gives no row; and the count rule of A09,
{lit}`count(customer)` is {lit}`count(*)` for a NOT NULL column, over every database with the
catalog of {lit}`orders`. -/

namespace SelectCountCases
open Belay.Sqlite
open Belay.Sqlite.Model hiding Database
open SelectGroupCases

/-- The A08 query: the number of orders. -/
def countAll : Script := sql r"SELECT count(*) FROM orders"

/-- The A08 query has one statement. -/
theorem countAll_one : countAll.statements.length = 1 := rfl

/-- A08 with the catalog fact: for every database with the catalog of {name}`orders` and every
environment, {name}`countAll` returns a result, and each list of rows that SQLite may give for it
({name}`Run.returnsLists`) is one row with the number of stored rows of {lit}`orders`
({name}`ordersRows`), also the row of 0 when the table has no row. Proof sketch: the catalog and
the ungrouped COUNT rule determine the one row from the scan size. -/
theorem count_rows (db : Database) (env : Env) (schema : db.HasCatalog orders) :
    (db.run (query countAll countAll_one) env).returnsLists
      (· = [[.integer (ordersRows db).length]]) := by
  rw [← orders_scan db schema]
  sql_select [schema]

/-- A08 for a grouped query: for every database with the catalog of {name}`orders` and no stored
row of {lit}`orders`, and every environment, the program {name}`query` of {name}`byCustomer`, run
at the initial context, ends with the empty list of rows: an empty table has no group. Proof
sketch: each list of {name}`customer_counts` has a row for each group
({name}`Run.returnsResult.mono`), because the groups are a partition of the rows and each group
has a row ({name}`KeyPartition.ne_nil`). -/
theorem grouped_empty (db : Database) (env : Env) (schema : db.HasCatalog orders)
    (empty : ordersRows db = []) :
    (db.run (query byCustomer) env).returnsLists (· = []) := by
  refine (customer_counts db env schema).mono fun _ counts list arranged => ?_
  obtain ⟨found, partition, ⟨_, _, rfl⟩, _⟩ := counts list arranged
  have flat := List.flatten_eq_nil_iff.mp (List.perm_nil.mp (partition.1.trans (.of_eq empty)))
  exact (List.eq_nil_iff_forall_not_mem.mpr fun g h => partition.ne_nil h (flat g h)) ▸ rfl

/-- A08 contrast: an empty source does not make an empty aggregate result. {name}`orders` has no
order, and {name}`countAll` returns the row of 0 there ({name}`Run.returnsBag`), not an empty
result. -/
theorem empty_source_contrast :
    (orders.run (query countAll countAll_one)).returnsBag [[.integer 0]] ∧
      ¬ (orders.run (query countAll countAll_one)).returnsResult (· = []) :=
  ⟨by decide +kernel, by decide +kernel⟩

/-- The count query of A09: the number of customer cells that are not NULL, and the number of
orders. -/
def countCustomers : Script := sql r"SELECT count(customer), count(*) FROM orders"

/-- For every database with the catalog of {name}`orders`, the columns {lit}`customer` (1) and
{lit}`amount` (2) are not NULL on any row of the scan. Proof sketch: {name}`Database.mem_scanAt`
gives the row width and the NOT NULL cells. -/
theorem ordersRows_notNull (db : Database) (schema : db.HasCatalog orders) {index : Nat}
    (column : index = 1 ∨ index = 2) :
    ∀ row ∈ ordersRows db, (cell index row).isNull = false := by
  rw [← orders_scan db schema]
  rcases column with rfl | rfl <;> sql_select [schema]

/-- A09 count rule: for every database with the catalog of {name}`orders` and every environment,
{name}`countCustomers` returns a result, and each list of rows that SQLite may give for it
({name}`Run.returnsLists`) is one row whose two cells are both the number of stored rows: the
column {lit}`customer` is NOT NULL, so {lit}`count(customer)` is {lit}`count(*)`. Proof sketch:
{name}`Run.query_returns_ready_catalog` exposes the group. By {name}`count_of_valid` and
{name}`ordersRows_notNull`, COUNT of the customer counts every row. The COUNT of rows reads
the same size by {name}`eval_null_choice`. -/
theorem count_customers (db : Database) (env : Env) (schema : db.HasCatalog orders) :
    (db.run (query countCustomers) env).returnsLists
      (· = [[.integer (ordersRows db).length, .integer (ordersRows db).length]]) := by
  refine Run.query_returns_ready_catalog (schema := schema) (each := fun _ meaning list arr => ?_)
  rw [Bags.Ranked.arrange_canon] at arr
  rw [orders_scan db schema] at meaning
  obtain ⟨choice, valid, rfl⟩ :=
    Resolved.Query.arrange_meaningOn_ungrouped rfl rfl rfl rfl rfl rfl rfl meaning arr
  rw [Resolved.filtered_of_filter_none _ rfl] at valid ⊢
  have count := count_of_valid (columnCall_valid valid (call := .count (.column 1)) (index := 0)
    rfl) (.column 1)
  have size := eval_null_choice (columnCall_valid valid (index := 1) (call := .countRows) rfl)
  have keep : ((ordersRows db).filter fun r => !(cell 1 r).isNull) = ordersRows db :=
    List.filter_eq_self.mpr fun r h => by simp [ordersRows_notNull db schema (.inl rfl) r h]
  change [[(Resolved.Aggregate.count (.column 1)).eval _ _ _, Resolved.Aggregate.countRows.eval
    _ _ _]] = _
  rw [count, size, keep]

/-- An order whose customer is NULL, in a table whose column {lit}`customer` accepts NULL. -/
def nullable : Database := db! r"
  CREATE TABLE orders (id INTEGER PRIMARY KEY, customer TEXT, amount INTEGER NOT NULL);
  INSERT INTO orders VALUES (1, NULL, 10);"

/-- A09 count contrast: without NOT NULL, {lit}`count(customer)` is not {lit}`count(*)`. On
{name}`nullable` the query returns the one row of 0 and 1 ({name}`Run.returnsBag`). -/
theorem nullable_count_contrast :
    (nullable.run (query countCustomers)).returnsBag [[0, 1]] := by
  decide +kernel

#print axioms count_rows
#print axioms grouped_empty
#print axioms empty_source_contrast
#print axioms count_customers
#print axioms nullable_count_contrast

end SelectCountCases
