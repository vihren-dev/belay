import SelectExtremumCases

set_option doc.verso true
set_option sql.check false
set_option maxRecDepth 8192

/-! Acceptance case A09, the empty and NULL cases (ADR 0027), through the all-NULL rule
({lit}`Aggregate.eval_allNull`): over every database with the catalog of {lit}`orders` and no
stored row, {lit}`min`, {lit}`max`, {lit}`sum`, {lit}`avg` and {lit}`group_concat` are NULL and
{lit}`total` is 0.0, in one row; over every database with the catalog of {lit}`nullable` whose
customers are all NULL, the same holds for {lit}`customer`, and {lit}`count(customer)` is 0 where
{lit}`count(*)` counts the rows. -/

namespace SelectNullAggregateCases
open Belay.Sqlite
open Belay.Sqlite.Model hiding Database
open SelectGroupCases SelectCountCases SelectExtremumCases

/-- The A09 query of every aggregate of the amounts and the joined customers. -/
def emptyAggregates : Script :=
  sql r"SELECT min(amount), max(amount), sum(amount), avg(amount), total(amount),
    group_concat(customer) FROM orders"

/-- The aggregate calls in the output of {name}`emptyAggregates`, in column order. -/
def emptyCalls : List Resolved.Aggregate :=
  [.min (.column 2) .binary, .max (.column 2) .binary, .sum (.column 2), .avg (.column 2),
    .total (.column 2), .groupConcat (.column 1) none]

/-- For every database with the catalog of {name}`orders` and no stored row, and in every
environment, {name}`emptyAggregates` returns a result. Each permitted list contains one row.
MIN, MAX, SUM, AVG and {lit}`GROUP_CONCAT` give NULL. TOTAL gives real zero.
Proof sketch: {name}`eval_empty_choice` gives the value for each call and
{name}`aggregate_record` puts these values in column order. -/
theorem empty_aggregates (db : Database) (env : Env) (schema : db.HasCatalog orders)
    (empty : ordersRows db = []) :
    (db.run (query emptyAggregates) env).returnsLists
      (· = [[.null, .null, .null, .null, realValue (Float.ofInt 0), .null]]) := by
  refine Run.query_returns_ready_catalog (schema := schema)
    (noOverflow := by rw [orders_scan db schema, empty]; decide +kernel)
    (each := fun meant meaning list arranged => ?_)
  rw [Bags.Ranked.arrange_canon] at arranged
  rw [orders_scan db schema] at meaning
  obtain ⟨choice, valid, rfl⟩ :=
    Resolved.Query.arrange_meaningOn_ungrouped rfl rfl rfl rfl rfl rfl rfl meaning arranged
  rw [Resolved.filtered_of_filter_none _ rfl, empty] at valid ⊢
  rw [aggregate_record valid emptyCalls rfl (fun call => call.eval (.bound []) [])
    (fun _ _ _ certified => eval_empty_choice certified)]
  decide +kernel

/-- The catalog table of {name}`nullable`. -/
def nullableShape : CatalogTable :=
  ((nullable.raw.catalog.findTable (name! "orders")).get (by decide +kernel)).2

/-- The scan of the table {lit}`orders` of a database with the catalog of {name}`nullable`. -/
abbrev nullableRows (db : Database) : List (List Value) :=
  Resolved.sourceRows { shape := nullableShape, rows := db.raw.rows.getD 0 [] }

/-- For every database with the catalog of {name}`nullable`, the scan of the table at position 0
({name}`Database.scanAt`) is {name}`nullableRows`. Proof sketch:
{name}`Database.table_of_catalog`. -/
theorem nullable_scan (db : Database) (schema : db.HasCatalog nullable) :
    db.scanAt 0 = nullableRows db :=
  (Database.table_of_catalog schema (shape := nullableShape) (by decide +kernel)).2

/-- The A09 query of every aggregate of the customers, and the number of rows. -/
def nullCustomers : Script :=
  sql r"SELECT min(customer), max(customer), sum(customer), group_concat(customer),
    count(customer), count(*) FROM orders"

/-- The query to which {name}`nullCustomers` resolves; its last {lit}`max` call decides the row of
the group. -/
def nullQuery : Resolved.Query :=
  { sources := [.first 0], filter := none, aggregate := true, groupBy := [], orderBy := [],
    offset := 0, limit := none, deciding := some (.max (.column 1) .binary),
    columns := [.aggregate (.min (.column 1) .binary), .aggregate (.max (.column 1) .binary),
      .aggregate (.sum (.column 1)), .aggregate (.groupConcat (.column 1) none),
      .aggregate (.count (.column 1)), .aggregate .countRows],
    names := ["min(customer)", "max(customer)", "sum(customer)", "group_concat(customer)",
      "count(customer)", "count(*)"] }

/-- For every database with the catalog of {name}`nullable`, assume that each scanned customer
is NULL. In every environment, {name}`nullCustomers` returns a result. Each permitted list
contains one row. MIN, MAX, SUM and {lit}`GROUP_CONCAT` give NULL. COUNT of the customer gives zero.
COUNT of the rows gives the size of the scan.
Proof sketch: {name}`sumOrderTest_of_nulls` excludes overflow. The valid choices for the
ungrouped row give the stated values by {name}`eval_null_choice`. -/
theorem null_customers (db : Database) (env : Env) (schema : db.HasCatalog nullable)
    (nulls : ∀ row ∈ nullableRows db, (cell 1 row).isNull = true) :
    (db.run (query nullCustomers) env).returnsLists
      (· = [[.null, .null, .null, .null, .integer 0, .integer (nullableRows db).length]]) := by
  have noOverflow : nullQuery.overflowOutcome (Resolved.EvalContext.bound []) (db.scanAt 0) =
      some false := by
    rw [nullable_scan db schema, Resolved.Query.overflowOutcome,
      Resolved.filtered_of_filter_none _ (query := nullQuery) rfl,
      Resolved.queryGroups_ungrouped _ (query := nullQuery) rfl]
    have never := sumOrderTest_of_nulls (values := (nullableRows db).map (cell 1))
      (by simpa using nulls)
    simp [nullQuery, Resolved.Query.overflowExits, Resolved.Aggregate.overflowExit,
      never]
  refine Run.query_returns_ready_catalog (selected := nullQuery) (schema := schema)
    (noOverflow := noOverflow) (each := fun meant meaning list arranged => ?_)
  rw [Bags.Ranked.arrange_canon] at arranged
  rw [nullable_scan db schema] at meaning
  obtain ⟨choice, valid, rfl⟩ :=
    Resolved.Query.arrange_meaningOn_ungrouped rfl rfl rfl rfl rfl rfl rfl meaning arranged
  rw [Resolved.filtered_of_filter_none _ rfl] at valid ⊢
  generalize nullableRows db = rows at nulls valid ⊢
  have read (i : Nat) (call : Resolved.Aggregate)
      (col : nullQuery.columns[i]? = some (.aggregate call)) :=
    eval_null_choice (columnCall_valid valid col)
  simp [Resolved.Query.groupRecord, nullQuery, read 0 _ rfl nulls,
    read 1 _ rfl nulls, read 2 _ rfl nulls, read 3 _ rfl nulls, read 4 _ rfl nulls, read 5 _ rfl]

/-- A09 instances: {name}`orders` has no row, and the one customer of {name}`nullable` is NULL. -/
example : (orders.run (query emptyAggregates)).returnsLists
      (· = [[.null, .null, .null, .null, realValue (Float.ofInt 0), .null]]) ∧
    (nullable.run (query nullCustomers)).returnsLists
      (· = [[.null, .null, .null, .null, .integer 0, .integer (nullableRows nullable).length]]) :=
  ⟨empty_aggregates orders Env.default rfl (by decide +kernel),
    null_customers nullable Env.default rfl (by decide +kernel)⟩

#print axioms empty_aggregates
#print axioms nullable_scan
#print axioms sumOrderTest_of_nulls
#print axioms null_customers

end SelectNullAggregateCases
