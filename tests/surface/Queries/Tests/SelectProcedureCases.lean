import SelectFilterCases
import SelectComparisonCases
import SelectCardinalityCases
import SelectCountCases
import SelectHavingCases
import SelectOrderCases

set_option doc.verso true

/-! The core set of the SELECT acceptance cases (A01, A02, A03, A04, A08, A10, A13 and A14), each
proved by the procedure {lit}`sql_select` with the catalog fact as its only hint, and one phase
claim without a run. The hint names no rule and no query: the procedure chooses the execution
rule, the phase rules and the evaluation laws. For the grouped query, the meaning rule covers each
permitted output. The schemas and scripts come from the individual case modules. -/

namespace SelectProcedureCases
open Belay.Sqlite
open Belay.Sqlite.Model hiding Database
open SelectProjectionCases SelectGroupCases SelectCountCases SelectHavingCases

open SelectFilterCases SelectComparisonCases SelectCardinalityCases SelectOrderCases
variable (db : Database) (env : Env)

/-- A01: for every database with the catalog of {name}`invoices` and every environment, the
motivating query returns a result, and each of its rows has a first cell that is not NULL
({name}`firstCellPresent`). -/
theorem customer_present (schema : db.HasCatalog invoices) :
    (db.run (query customerOfFirst customerOfFirst_one) env).returnsRows firstCellPresent := by
  sql_select [schema]

/-- A02: for every database with the catalog of {name}`notes`, whose column {lit}`note` accepts
NULL, and every environment, the query of the present notes returns a result, and each of its rows
has a first cell that is not NULL. -/
theorem present_notes (schema : db.HasCatalog notes) :
    (db.run (query presentNotes presentNotes_one) env).returnsRows
      firstCellPresent := by
  sql_select [schema]

/-- A03: for every database with the catalog of {name}`invoices`, every environment and every
value {lit}`minimum`, the query of the amounts above the minimum returns a result, and each of its
rows is one value above the bound minimum ({name}`boundValue`) under the comparison of an INTEGER
column with {lit}`BINARY` ({name}`aboveMinimum`). -/
theorem amounts_above (minimum : Value) (schema : db.HasCatalog invoices) :
    (db.run (query (above minimum) (above_one minimum)) env).returnsRows
      (aboveMinimum (some .integer) .binary (boundValue minimum)) := by
  sql_select [schema]

/-- A04: for every database with the catalog of {name}`invoices` and every environment, the query
of every customer returns a result, and each list of rows that SQLite may give for it
({name}`Run.returnsLists`) is a permutation of the customer cells of the scanned rows
({name}`Database.scanAt`), one row for each scanned row. -/
theorem customers_perm (schema : db.HasCatalog invoices) :
    (db.run (query customers customers_one) env).returnsLists
      fun result => result.Perm ((db.scanAt 0).map fun row => [row.getD 1 .null]) := by
  sql_select [schema]

/-- A08: for every database with the catalog of {name}`orders` and every environment,
{lit}`count(*)` returns a result, and each list of rows that SQLite may give for it
({name}`Run.returnsLists`) is one row with the number of scanned rows, also 0 for no row. -/
theorem count_rows (schema : db.HasCatalog orders) :
    (db.run (query countAll countAll_one) env).returnsLists
      (· = [[.integer (db.scanAt 0).length]]) := by
  sql_select [schema]

/-- A10: for every database with the catalog of {name}`orders` and every environment, the program
{name}`query` of the repeat customers, run at the initial context, ends with a list of rows that
is {name}`KeptCounts` of the scanned rows for the customer under {lit}`NOCASE` and the threshold
1: a permutation of one row for each group of the scanned rows by the customer that has more than
one row, with the customer of some row of the group and the number of rows. SQLite may read the
customer from any row of the group, so the query has no listed result on each database. -/
theorem repeat_customers (schema : db.HasCatalog orders) :
    (db.run (query repeatCustomers) env).returnsLists
       (KeptCounts (·.getD 1 .null) .nocase 1 (db.scanAt 0)) := by
  sql_select [schema]

/-- A13: for every database with the catalog of {name}`orders` and every environment, the query of
the ids by descending amount returns a result, and each list of rows that SQLite may give for it
({name}`Run.returnsLists`) is the ids of a permutation of the scanned rows in which the amount of
each row is at least the amount of every later row under {lit}`BINARY`. -/
theorem ids_descending (schema : db.HasCatalog orders) :
    (db.run (query idsDescending idsDescending_one) env).returnsLists fun result =>
      ∃ ordered : List (List Value), ordered.Perm (db.scanAt 0) ∧
        ordered.Pairwise (fun a b => (Collation.binary.compare (cell 2 b) (cell 2 a)).isLE) ∧
        result = ordered.map fun row => [row.getD 0 .null] := by
  sql_select [schema]

/-- A14: for every database with the catalog of {name}`orders` and every environment, the query of
the window {lit}`LIMIT 2 OFFSET 1` returns a result, and each list of rows that SQLite may give
for it ({name}`Run.returnsLists`) is such that:

* it has the smaller of 2 and the number of scanned rows less one rows;
* it is the ids of a permutation of a sublist of the scanned rows in which the amount of each row
  is at most the amount of every later row under {lit}`BINARY`. -/
theorem ids_window (schema : db.HasCatalog orders) :
    (db.run (query idsWindow idsWindow_one) env).returnsLists fun result =>
      result.length = min 2 ((db.scanAt 0).length - 1) ∧
      ∃ picked : List (List Value), (∃ chosen, chosen.Sublist (db.scanAt 0) ∧ picked.Perm chosen) ∧
        picked.Pairwise (fun a b => (Collation.binary.compare (cell 2 a) (cell 2 b)).isLE) ∧
        result = picked.map fun row => [row.getD 0 .null] := by
  sql_select [schema]

/-- A phase claim without a run and without a membership hypothesis: for every context and rows,
the records of the query of the ids by descending amount ({name}`idsByAmount`) are, for each row
in order, its id as the result row and its amount as the sort value. The goal reads the records of
a resolved query, so the procedure accepts it; the hint unfolds the query. -/
theorem ids_records (context : Resolved.EvalContext) (rows : List (List Value)) :
    (idsByAmount true 0 none).uniqueRecords context rows =
      rows.map fun row => ([row.getD 0 .null], [row.getD 2 .null]) := by
  sql_select [idsByAmount]

end SelectProcedureCases

#print axioms SelectProcedureCases.customer_present
#print axioms SelectProcedureCases.present_notes
#print axioms SelectProcedureCases.amounts_above
#print axioms SelectProcedureCases.customers_perm
#print axioms SelectProcedureCases.count_rows
#print axioms SelectProcedureCases.repeat_customers
#print axioms SelectProcedureCases.ids_descending
#print axioms SelectProcedureCases.ids_window
#print axioms SelectProcedureCases.ids_records
