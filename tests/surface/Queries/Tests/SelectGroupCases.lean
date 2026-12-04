import SelectGroupMeaning

set_option doc.verso true
set_option sql.check false
set_option maxRecDepth 8192

/-! Acceptance cases of the group rules of ADR 0027: A07, {lit}`GROUP BY` with a column term and
with an expression term over every database with the catalog of {lit}`orders`, with a witness and
the contrasts of collated keys and of a grouping key that can fail. -/

namespace SelectGroupCases
open Belay.Sqlite
open Belay.Sqlite.Model hiding Database

/-- The A07 query with a column term: the number of orders of each customer, most orders first. -/
def byCustomer : Script :=
  sql r"SELECT customer, count(*) FROM orders GROUP BY customer ORDER BY 2 DESC"

/-- A07 with a column term: for every database with the catalog of {name}`orders` and every
environment, the program {name}`query` of {name}`byCustomer`, run at the initial context, ends
with a list of rows, and each list of rows that SQLite may give for it is {name}`KeyCounts` of the
customer cell under {lit}`NOCASE` over the stored rows of {lit}`orders` ({name}`ordersRows`). The
table can have any rows, also none: then there is no group and the result is empty. The model
lists the results on some databases and gives a permitted result on others, for example when two
customer cells of one group differ; the claim covers both. Proof sketch: for the catalog the
statement resolves to {name}`countQuery` of the column, which is calm;
{name}`Run.query_returns_ready_catalog` reduces the claim to the meaning of the query over the
scan, and {name}`keyCounts_of_meaning` gives it. -/
theorem customer_counts (db : Database) (env : Env) (schema : db.HasCatalog orders) :
    (db.run (query byCustomer) env).returnsLists
      (KeyCounts (·.getD 1 .null) .nocase (ordersRows db)) := by
  rw [← orders_scan db schema]
  sql_select [schema]

/-- The A07 query with an expression term: the number of orders above 5 and of the others, the
larger number first. -/
def byLarge : Script :=
  sql r"SELECT amount > 5, count(*) FROM orders GROUP BY amount > 5 ORDER BY 2 DESC"

/-- The term {lit}`amount > 5` of {name}`byLarge`, with the integer affinity of the column. -/
def largeTerm : Resolved.Expr := .compare .gt (some .integer) (.column 2) (.literal (.integer 5))

/-- A07 with an expression term: for every database with the catalog of {name}`orders` and every
environment, the program {name}`query` of {name}`byLarge`, run at the initial context, ends with a
list of rows, and each list of rows that SQLite may give for it is {name}`KeyCounts` of the value
of {lit}`amount > 5` ({name}`largeTerm`) over the stored rows. Proof sketch: as
{name}`customer_counts`, with the count query of the expression. -/
theorem large_counts (db : Database) (env : Env) (schema : db.HasCatalog orders) :
    (db.run (query byLarge) env).returnsLists
      (KeyCounts (largeTerm.eval (.bound [])) .binary (ordersRows db)) := by
  rw [← orders_scan db schema]
  sql_select [schema]

/-- A07 witness: {name}`mixed` has the catalog of {name}`orders`, and for every environment:
- each list of rows that SQLite may give for {name}`byCustomer`, run at the initial context, is
  the customer of the two orders of {lit}`acme` with the count 2, then {lit}`zeta` with the count
  1; the customer cell is {lit}`'acme'` or {lit}`'ACME'`, as SQLite may read either row of the
  group;
- {name}`byLarge` returns the two values of {lit}`amount > 5` with 2 and 1 orders, in this order
  ({name}`orderedResult`).

The counts differ, so {lit}`ORDER BY 2 DESC` fixes the order of the rows. Proof sketch: the
different counts fix the group order. {name}`mem_picks` includes the chosen rows, and the kernel
checks their spellings. -/
theorem counts_witness (env : Env) :
    mixed.HasCatalog orders ∧
      ((mixed.run (query byCustomer) env).returnsLists fun rows =>
        rows = [[("acme" : Value), 2], ["zeta", 1]] ∨
        rows = [[("ACME" : Value), 2], ["zeta", 1]]) ∧
      (mixed.run (query byLarge)).returnsResult (· = orderedResult [[1, 2], [0, 1]]) := by
  refine ⟨mixed_catalog, ?_, by decide +kernel⟩
  refine Run.query_returns_ready_catalog (schema := mixed_catalog)
    (each := fun _ meaning list arr => ?_)
  rw [Bags.Ranked.arrange_canon] at arr
  let groups := Resolved.groups (.bound []) [(.column 1, .nocase)] (mixed.scanAt 0)
  obtain ⟨moved, perm, ⟨pick, picked, rfl⟩, sorted⟩ :=
    countLists_of_meaning _ _ _ _ rfl meaning arr
  have only : ∀ order ∈ Bags.permutationsOf groups,
      order.Pairwise (fun a b => b.length ≤ a.length) → order = groups := by decide +kernel
  obtain rfl := only moved (Bags.mem_permutationsOf.mpr perm) sorted
  let option (g : List ResultRow) row := some [cell 1 row, .integer g.length]
  have chosen := mem_picks (fun g => g.map (option g)) groups
    (fun g h => List.mem_map_of_mem (picked g h))
  rw [List.filterMap_eq_map'] at chosen
  have candidates : ∀ result : List ResultRow, result ∈ picks (fun g => g.map (option g)) groups →
      result = [[("acme" : Value), 2], ["zeta", 1]] ∨
      result = [[("ACME" : Value), 2], ["zeta", 1]] := by
    decide +kernel
  exact candidates _ chosen

/-- A07 contrast: collated key equality does not make equal values. The first two stored rows of
{name}`mixed` have the same customer under {lit}`NOCASE`, so they are in one group, but their
customer cells differ. -/
theorem collated_contrast :
    SameKey (·.getD 1 .null) .nocase ((ordersRows mixed).getD 0 []) ((ordersRows mixed).getD 1 []) ∧
      cell 1 ((ordersRows mixed).getD 0 []) ≠ cell 1 ((ordersRows mixed).getD 1 []) := by
  unfold SameKey
  decide +kernel

/-- A query whose grouping term can fail: {lit}`abs` of the least 64-bit integer has no 64-bit
integer. -/
def byAbsolute : Script := sql r"SELECT count(*) FROM orders GROUP BY abs(amount)"

/-- An order whose amount is the least 64-bit integer. -/
def extreme : Database := db! r"
  CREATE TABLE orders (id INTEGER PRIMARY KEY,
    customer TEXT NOT NULL COLLATE NOCASE, amount INTEGER NOT NULL);
  INSERT INTO orders VALUES (1, 'acme', -9223372036854775808);"

/-- A07 contrast: a grouping key that can fail is a fault obligation. The run of
{name}`byAbsolute` over {name}`extreme` returns neither a result nor an error: the model does not
describe the step, so no claim about its groups holds there. -/
theorem fallible_key_contrast :
    extreme.HasCatalog orders ∧ ¬ (extreme.run (query byAbsolute)).returnsResult (fun _ => True) ∧
      ¬ (extreme.run (query byAbsolute)).returnsError (fun _ => True) :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩

#print axioms keyCounts_of_meaning
#print axioms customer_counts
#print axioms large_counts
#print axioms counts_witness
#print axioms collated_contrast
#print axioms fallible_key_contrast

end SelectGroupCases
