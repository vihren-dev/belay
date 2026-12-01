import SelectProjectionCases

set_option doc.verso true
set_option sql.check false
set_option maxRecDepth 8192

/-! Acceptance case A04 of the projection and filter rules of ADR 0027: a plain projection keeps the
number of rows of its table and each duplicate, and a filter bounds the number of rows, each over
every database with generic table and column premises; the contrast shows that a property of each row
gives neither a number of rows nor distinct rows. -/

namespace SelectCardinalityCases
open Belay.Sqlite
open Belay.Sqlite.Model hiding Database
open SelectProjectionCases

/-- The query of A04: every customer, with no filter. -/
def customers : Script := sql r"SELECT customer FROM invoices"

/-- The query of A04 has one statement. -/
theorem customers_one : customers.statements.length = 1 := rfl

/-- A04 with generic premises: for every database and environment, when the catalog has a table
{lit}`invoices` at a position with a column {lit}`customer`, the query of every customer returns a
result, and each list of rows that SQLite may give for it ({name}`Run.returnsLists`) is a
permutation of the customer cells of the stored rows of the table, one row for each stored row. So
the list has as many rows as the table, and each row occurs as often as the customer occurs in the
table. Proof sketch: the resolution laws give the simple query of the table without a condition;
{name}`Run.query_returnsResult_calmTable` reduces the claim to the possible results over the scan;
{name}`Resolved.Query.perm_of_mem_possibleResults_plain` makes each list that a result permits a
permutation of the outputs of all scanned rows, and the scan is a permutation of the stored rows
({name}`sourceRows_perm`). -/
theorem customers_perm (db : Database) (env : Env) {position customerIndex : Nat} {table : CatalogTable}
    (found : db.raw.catalog.findTable (name! "invoices") = some (position, table))
    (customerFound : columnPosition table.columns (name! "customer") = some customerIndex) :
    (db.run (query customers customers_one) env).returnsLists fun result =>
      result.Perm ((db.raw.rows.getD position []).map fun stored => [stored.values.getD customerIndex .null]) := by
  obtain ⟨names, resolved⟩ := resolveStatement_select_column runContext (db.raw.connection env.counters).resolveState
    { table := name! "invoices", alias := none } none position table none (name! "customer") "customer" rfl rfl rfl
    found customerFound (FilterResolves.of_none _ _ _ _)
  rw [Run.returnsLists, Run.query_returnsResult_calmTable (script := customers) rfl customers_one db env (runScriptStep_output_of_resolved resolved) rfl
    (Database.table_of_findTable _ _ _ _ found)
    (Resolved.Statement.simpleColumn_calm _ _ _ _ (by simp)) rfl rfl rfl
    (Resolved.Query.overflowOutcome_of_sumFree rfl _) rfl
    (Resolved.Query.permittedOn_of_plain rfl rfl)]
  intro result member listed arranged
  have perm := Resolved.Query.perm_of_mem_possibleResults_plain rfl rfl rfl rfl rfl member arranged
  rw [Resolved.filtered_of_filter_none _ rfl] at perm
  refine perm.trans (((sourceRows_perm _).map _).trans ?_)
  simp [Function.comp_def, Resolved.Query.rowOutput, Resolved.Query.simple, Resolved.Expr.eval_column,
    List.getD_eq_getElem?_getD]

/-- A04 length: under the premises of {name}`customers_perm`, the query of every customer returns a
result whose bag of rows ({name}`Bags.Ranked.toBag`) has exactly as many rows as the table has.
Proof sketch: the result permits a list ({name}`Bags.Ranked.arrange_nonempty`) with as many rows as
the bag ({name}`Bags.Ranked.mem_toBag_of_arrange`), and a permutation keeps the length
({name}`Run.returnsResult.mono`). -/
theorem customers_length (db : Database) (env : Env) {position customerIndex : Nat} {table : CatalogTable}
    (found : db.raw.catalog.findTable (name! "invoices") = some (position, table))
    (customerFound : columnPosition table.columns (name! "customer") = some customerIndex) :
    (db.run (query customers customers_one) env).returnsResult
      (·.toBag.card = (db.raw.rows.getD position []).length) :=
  (customers_perm db env found customerFound).mono fun result each => by
    obtain ⟨listed, arranged⟩ := Bags.Ranked.arrange_nonempty result
    rw [(Bags.Ranked.mem_toBag_of_arrange arranged []).2]
    simpa using (each listed arranged).length_eq

/-- The query of the filter bound of A04: the customers of the invoices with a positive amount. -/
def payingCustomers : Script := sql r"SELECT customer FROM invoices WHERE amount > 0"

/-- The filter query has one statement. -/
theorem payingCustomers_one : payingCustomers.statements.length = 1 := rfl

/-- A04 filter bound: for every database and environment, when the catalog has a table
{lit}`invoices` at a position with the columns {lit}`customer` and {lit}`amount`, the query of the
customers with a positive amount returns a result whose bag of rows ({name}`Bags.Ranked.toBag`) has
at most as many rows as the table has. Proof sketch: as {name}`customers_perm`; the bag has as many
rows as a list that the result permits ({name}`Bags.Ranked.mem_toBag_of_arrange`), whose length is
at most the number of the query's records
({name}`Resolved.Query.length_le_of_mem_possibleResults`), which are the kept rows, a sublist of the
scan ({name}`Resolved.filtered_sublist`). -/
theorem paying_length_le (db : Database) (env : Env) {position customerIndex amountIndex : Nat}
    {table : CatalogTable}
    (found : db.raw.catalog.findTable (name! "invoices") = some (position, table))
    (customerFound : columnPosition table.columns (name! "customer") = some customerIndex)
    (amountFound : columnPosition table.columns (name! "amount") = some amountIndex) :
    (db.run (query payingCustomers payingCustomers_one) env).returnsResult
      (·.toBag.card ≤ (db.raw.rows.getD position []).length) := by
  have resolves := FilterResolves.of_term (dqs := runContext.profile.dqsDml)
    (scope := tableScope db.raw.catalog { table := name! "invoices", alias := none } position table) (aliases := [])
    (shapes := { later := [] })
    (term := .compare .gt (.identifier (name! "amount") .none) (.numeric "0")) (by simp [namesAlias])
    (by simp [resolveOperand_compare_of_notBoolean _ (Syntax.Expr.numeric "0") rfl,
      resolveOperand_identifier_table amountFound, resolveOperand_numeric]; rfl)
  obtain ⟨names, resolved⟩ := resolveStatement_select_column runContext (db.raw.connection env.counters).resolveState
    { table := name! "invoices", alias := none } _ position table _ (name! "customer") "customer" rfl rfl rfl found
    customerFound resolves
  rw [Run.query_returnsResult_calmTable (script := payingCustomers) rfl payingCustomers_one db env (runScriptStep_output_of_resolved resolved) rfl
    (Database.table_of_findTable _ _ _ _ found) ?calm rfl rfl rfl ?noOverflow rfl
    (Resolved.Query.permittedOn_of_plain rfl rfl)]
  · intro result member
    obtain ⟨listed, arranged⟩ := Bags.Ranked.arrange_nonempty result
    rw [(Bags.Ranked.mem_toBag_of_arrange arranged []).2]
    have bound := Resolved.Query.length_le_of_mem_possibleResults member arranged
    rw [← List.length_map (f := Prod.fst), Resolved.Query.uniqueRecords_outputs_plain _ rfl rfl rfl,
      List.length_map] at bound
    refine Nat.le_trans bound (Nat.le_trans (Resolved.filtered_sublist _ _ _).length_le ?_)
    rw [(sourceRows_perm _).length_eq, List.length_map]
    exact Nat.le_refl _
  · refine Resolved.Statement.simpleColumn_calm _ _ _ _ fun expression member => ?_
    simp only [Option.toList_some, List.mem_singleton] at member
    subst member
    exact (Resolved.Expr.calm_compare ..).mpr ⟨Resolved.Expr.calm_column _, Resolved.Expr.calm_literal _⟩
  · exact Resolved.Query.overflowOutcome_of_sumFree rfl _

/-- Two invoices of the same customer. -/
def repeated : Database := db! r"
  CREATE TABLE invoices (id INTEGER PRIMARY KEY, customer TEXT NOT NULL, amount INTEGER NOT NULL);
  INSERT INTO invoices VALUES (1, 'acme', 10), (2, 'acme', 0);"

/-- A04 witness: on {name}`repeated`, the query of every customer keeps the duplicate customer (the
bag of the rows has the customer two times, {name}`Run.returnsBag`), and the filter keeps one of the
two rows. -/
theorem duplicate_witness :
    (repeated.run (query customers customers_one)).returnsBag
      [[.text "acme".toUTF8.toList], [.text "acme".toUTF8.toList]] ∧
      (repeated.run (query payingCustomers payingCustomers_one)).returnsResult (·.toBag.card = 1) :=
  ⟨by decide +kernel, by decide +kernel⟩

/-- A04 contrast: a property of each row gives neither a number of rows nor distinct rows. On
{name}`repeated` and on the empty {name}`invoices`, every row of the result of the query of every customer
has a non-NULL first cell; each list of rows that SQLite may give for the first result has two equal
rows ({name}`Run.returnsLists`), and the two results have different numbers of rows. Proof sketch:
{lit}`decide` for the claims on the bags; a list that the first result permits is a permutation of
the two equal rows of its bag ({name}`Bags.Ranked.arrange_toBag`). -/
theorem row_property_contrast :
    (repeated.run (query customers customers_one)).returnsRows firstCellPresent ∧
      (repeated.run (query customers customers_one)).returnsLists (fun rows => ¬ rows.Nodup) ∧
      (invoices.run (query customers customers_one)).returnsRows firstCellPresent ∧
      (invoices.run (query customers customers_one)).returnsResult (·.toBag.card = 0) := by
  refine ⟨by decide +kernel, (duplicate_witness.1).mono fun result bag rows arranged unique => ?_, by decide +kernel,
    by decide +kernel⟩
  have perm := Bags.Ranked.arrange_toBag arranged
  rw [bag, Bags.Bag.arrange_apply, Bags.Bag.ofList_eq_iff] at perm
  simpa using perm.nodup_iff.mp unique

#print axioms customers_perm
#print axioms customers_length
#print axioms paying_length_le
#print axioms duplicate_witness
#print axioms row_property_contrast

end SelectCardinalityCases
