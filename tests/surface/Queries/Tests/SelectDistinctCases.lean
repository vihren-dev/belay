import SelectGroupSupport

set_option doc.verso true
set_option sql.check false
set_option maxRecDepth 8192

/-! Acceptance case A12 of ADR 0027, through the distinct rules ({lit}`distinctRecords_rules`,
{lit}`Query.uniqueRecords_distinct`, {lit}`pairwise_sameOutput_perm`): over every database with the
catalog of {lit}`orders` whose customers that compare equal under {lit}`NOCASE` are the same
values, {lit}`SELECT DISTINCT customer` gives each customer once; when two such customers differ,
as {lit}`'acme'` and {lit}`'ACME'`, the model permits each spelling, and the run lists no
result, so a claim about the listed result ({lit}`Run.returnsResult`) does not hold. -/

namespace SelectDistinctCases
open Belay.Sqlite
open Belay.Sqlite.Model hiding Database
open SelectGroupCases

/-- The A12 query: each customer once. -/
def distinctCustomers : Script := sql r"SELECT DISTINCT customer FROM orders"

/-- The A12 query has one statement. -/
theorem distinctCustomers_one : distinctCustomers.statements.length = 1 := rfl

/-- The query to which {name}`distinctCustomers` resolves: the customer column, distinct under
{lit}`NOCASE`, the collation of the column. -/
def distinctQuery : Resolved.Query :=
  { sources := [.first 0], filter := none, aggregate := false, groupBy := [], columns := [.scalar (.column 1)],
    names := ["customer"], orderBy := [], offset := 0, limit := none, distinct := some [.nocase] }

/-- For every rows, the rows of the records of {name}`distinctQuery` before {lit}`DISTINCT` are the
customers of the rows, in order. Proof sketch: {name}`Resolved.records_outputs_plain`. -/
theorem distinctQuery_outputs (rows : List (List Value)) :
    (Resolved.records (Resolved.EvalContext.bound []) distinctQuery rows).map Prod.fst = rows.map fun row => [cell 1 row] := by
  rw [Resolved.records_outputs_plain _ rfl]
  rfl

/-- Distinct rule of {name}`distinctQuery`: for every rows whose customers that compare equal under
{lit}`NOCASE` are the same values, every result that the model permits and every list {lit}`L`
that the result permits ({name}`Bags.Ranked.arrange`):

* no two rows of {lit}`L` compare equal under {lit}`NOCASE` ({name}`Resolved.sameOutput`);
* each row of {lit}`L` is the customer of a row;
* the customer of each row is a row of {lit}`L`.

Proof sketch: {lit}`L` is a permutation of the distinct records
({name}`Resolved.Query.uniqueRecords_distinct`, {name}`Resolved.distinctRecords_rules`); a row that
the distinct records do not keep compares equal to a kept row, so the premise makes it that row. -/
theorem distinct_rule {rows L : List (List Value)} {result : Bags.Ranked (List Value)}
    (identical : ∀ a ∈ rows, ∀ b ∈ rows, Collation.nocase.compare (cell 1 a) (cell 1 b) = .eq → cell 1 a = cell 1 b)
    (member : result ∈ distinctQuery.possibleResults (Resolved.EvalContext.bound []) rows)
    (arranged : result.arrange L) :
    L.Pairwise (fun a b => Resolved.sameOutput [.nocase] a b = false) ∧
      (∀ row ∈ L, ∃ stored ∈ rows, row = [cell 1 stored]) ∧
      ∀ stored ∈ rows, [cell 1 stored] ∈ L := by
  have perm := Resolved.Query.perm_of_mem_possibleResults (query := distinctQuery) rfl rfl member arranged
  rw [Resolved.Query.uniqueRecords_distinct _ rfl rfl, Resolved.filtered_of_filter_none _ rfl] at perm
  obtain ⟨sublist, covers, apart⟩ := Resolved.distinctRecords_rules [.nocase]
    (Resolved.records (Resolved.EvalContext.bound []) distinctQuery rows)
  have outputs := distinctQuery_outputs rows
  have customer : ∀ record ∈ Resolved.records (Resolved.EvalContext.bound []) distinctQuery rows,
      ∃ stored ∈ rows, record.1 = [cell 1 stored] := fun record inRecords => by
    obtain ⟨stored, inRows, same⟩ := List.mem_map.mp (outputs ▸ List.mem_map_of_mem (f := Prod.fst) inRecords)
    exact ⟨stored, inRows, same.symm⟩
  refine ⟨Resolved.pairwise_sameOutput_perm _ (List.pairwise_map.mpr apart) perm, fun row inResult => ?_,
    fun stored inRows => ?_⟩
  · obtain ⟨kept, inKept, rfl⟩ := List.mem_map.mp (perm.subset inResult)
    exact customer kept (sublist.subset inKept)
  · obtain ⟨record, inRecords, same⟩ := List.mem_map.mp (outputs.symm ▸ List.mem_map_of_mem (f := fun row => [cell 1 row]) inRows)
    obtain ⟨kept, inKept, equal⟩ := covers record inRecords
    obtain ⟨other, inOther, keptIs⟩ := customer kept (sublist.subset inKept)
    have row : kept.1 = [cell 1 stored] := by
      rcases equal with rfl | equal
      · exact same
      · rw [keptIs, same] at equal
        rw [keptIs, identical other inOther stored inRows (by simpa [Resolved.sameOutput] using equal)]
    exact perm.symm.subset (List.mem_map.mpr ⟨kept, inKept, row⟩)

/-- A12: for every database with the catalog of {name}`orders` whose customers that compare equal
under {lit}`NOCASE` are the same values, and every environment, {name}`distinctCustomers` returns a
result, and in each list of rows that SQLite may give for it ({name}`Run.returnsLists`) no two rows
compare equal under {lit}`NOCASE`, each row is the customer of a stored row ({name}`ordersRows`),
and the customer of each stored row is a row. Proof sketch: the premise
makes the {lit}`DISTINCT` certain ({name}`Resolved.Query.distinctRecordsCertain`), so
{name}`Run.query_returnsResult_calmTable` applies; then {name}`distinct_rule`. -/
theorem distinct_customers (db : Database) (env : Env) (schema : db.HasCatalog orders)
    (identical : ∀ a ∈ ordersRows db, ∀ b ∈ ordersRows db,
      Collation.nocase.compare (cell 1 a) (cell 1 b) = .eq → cell 1 a = cell 1 b) :
    (db.run (query distinctCustomers distinctCustomers_one) env).returnsLists fun result =>
      result.Pairwise (fun a b => Resolved.sameOutput [.nocase] a b = false) ∧
        (∀ row ∈ result, ∃ stored ∈ ordersRows db, row = [cell 1 stored]) ∧
        ∀ stored ∈ ordersRows db, [cell 1 stored] ∈ result := by
  have resolved : resolveStatement runContext (db.raw.connection env.counters).resolveState
      (match distinctCustomers.statements with | (statement, _) :: _ => statement | [] => .begin) =
      .ok (.query distinctQuery [], (db.raw.connection env.counters).resolveState) := by
    rw [orders_state db env schema]
    decide +kernel
  have certain : distinctQuery.distinctRecordsCertain (Resolved.EvalContext.bound []) (ordersRows db) = true := by
    have records : Resolved.records (Resolved.EvalContext.bound []) distinctQuery (ordersRows db) =
        (ordersRows db).map fun row => ([cell 1 row], []) := rfl
    show Certificates.classesSingle (Resolved.sameRecord [.nocase])
      (Resolved.records (Resolved.EvalContext.bound []) distinctQuery
        (Resolved.filtered (Resolved.EvalContext.bound []) distinctQuery (ordersRows db))) = true
    rw [Resolved.filtered_of_filter_none _ (query := distinctQuery) rfl, Resolved.classesSingle_sameRecord_iff, records]
    intro a inA b inB same
    obtain ⟨storedA, inStoredA, rfl⟩ := List.mem_map.mp inA
    obtain ⟨storedB, inStoredB, rfl⟩ := List.mem_map.mp inB
    by_cases equal : Collation.nocase.compare (cell 1 storedA) (cell 1 storedB) = .eq
    · rw [identical storedA inStoredA storedB inStoredB equal]
    · simp [Resolved.sameRecord, Resolved.sameOutput, equal] at same
  rw [Run.returnsLists, Run.query_returnsResult_calmTable (script := distinctCustomers) rfl distinctCustomers_one db env (runScriptStep_output_of_resolved resolved) rfl
    (Database.table_of_findTable db.raw _ _ _ (orders_found db schema)) (by unfold Resolved.Statement.Calm; decide)
    rfl rfl rfl rfl
    (Resolved.Query.permittedOn_of_listableOn fun source found => by
      obtain rfl := Option.some.inj (found.symm.trans (Resolved.Query.source_first _ _ _ _ _ rfl
        (Database.table_of_findTable db.raw _ _ _ (orders_found db schema))))
      exact Resolved.Query.listableOn_of_ungrouped rfl certain)]
  exact fun result member _ arranged => distinct_rule identical member arranged

/-- {name}`mixed` with the two spellings of {lit}`acme` in the other order. -/
def swapped : Database := db! r"
  CREATE TABLE orders (id INTEGER PRIMARY KEY, customer TEXT NOT NULL COLLATE NOCASE, amount INTEGER NOT NULL);
  INSERT INTO orders VALUES (1, 'ACME', 10), (2, 'acme', 5), (3, 'zeta', 7);"

/-- Orders whose customers differ under {lit}`NOCASE`. -/
def plain : Database := db! r"
  CREATE TABLE orders (id INTEGER PRIMARY KEY, customer TEXT NOT NULL COLLATE NOCASE, amount INTEGER NOT NULL);
  INSERT INTO orders VALUES (1, 'acme', 10), (2, 'zeta', 5), (3, 'acme', 7);"

/-- A12 instance and contrast:

* on {name}`plain`, {name}`distinctCustomers` returns {lit}`acme` and {lit}`zeta`, each once, in
  an order that SQLite does not promise ({name}`Run.returnsBag`);
* on {name}`mixed` and on {name}`swapped`, {lit}`'acme'` and {lit}`'ACME'` compare equal under
  {lit}`NOCASE` but are different values: the kept spelling depends on the order in which
  SQLite reads the rows. Both runs succeed with a permitted output. Native SQLite 3.51.0
  gives {lit}`acme` on {name}`mixed` and {lit}`ACME` on {name}`swapped`. -/
example : (plain.run (query distinctCustomers distinctCustomers_one)).returnsBag
      [[.text "acme".toUTF8.toList], [.text "zeta".toUTF8.toList]] ∧
    (mixed.run distinctCustomers).outputs.map Output.isPermitted = [true] ∧
    (swapped.run distinctCustomers).outputs.map Output.isPermitted = [true] ∧
    (mixed.run (query distinctCustomers distinctCustomers_one)).returnsResult (fun _ => True) ∧
    (swapped.run (query distinctCustomers distinctCustomers_one)).returnsResult
      (fun _ => True) := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, ?_, ?_⟩
  all_goals exact ⟨by decide +kernel, trivial, fun _ _ => trivial⟩

#print axioms distinctQuery_outputs
#print axioms distinct_rule
#print axioms distinct_customers

end SelectDistinctCases
