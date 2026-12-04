import SelectGroupMeaning

set_option doc.verso true
set_option sql.check false
set_option maxRecDepth 8192

/-! Acceptance case A10 of the {lit}`HAVING` rule of ADR 0027: {lit}`HAVING count(*) > 1` keeps
exactly the groups of more than one row, over every database with the catalog of {lit}`orders`.
The witness and the contrasts on one database are in {lit}`SelectHavingWitness`. -/

namespace SelectHavingCases
open Belay.Sqlite
open Belay.Sqlite.Model hiding Database
open SelectGroupCases

/-- The A10 query: the customers with more than one order and their numbers of orders. -/
def repeatCustomers : Script :=
  sql r"SELECT customer, count(*) FROM orders GROUP BY customer HAVING count(*) > 1"

/-- A10 with the catalog fact: for every database with the catalog of {name}`orders` and every
environment, the program {name}`query` of {name}`repeatCustomers`, run at the initial context,
ends with a list of rows, and each list of rows that SQLite may give for it is {name}`KeptCounts`
of the customer cell under {lit}`NOCASE` with the threshold 1 over the stored rows of
{lit}`orders` ({name}`ordersRows`): exactly the groups of more than one order give a row. The
model lists the results on some databases and gives a permitted result on others; the claim covers
both. Proof sketch: for the catalog the statement resolves to {name}`havingQuery` of the customer
column. {name}`Run.query_returns_ready_catalog` and {name}`keptCounts_of_meaning` give the claim
for every arrangement. -/
theorem repeat_customers (db : Database) (env : Env) (schema : db.HasCatalog orders) :
    (db.run (query repeatCustomers) env).returnsLists
      (KeptCounts (·.getD 1 .null) .nocase 1 (ordersRows db)) := by
  rw [← orders_scan db schema]
  sql_select [schema]

#print axioms countCondition_truthy
#print axioms keptLists_of_meaning
#print axioms keptCounts_of_meaning
#print axioms repeat_customers

end SelectHavingCases
