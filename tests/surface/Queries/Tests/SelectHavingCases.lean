import SelectGroupMeaning

set_option doc.verso true
set_option sql.check false
set_option maxRecDepth 8192

/-! Acceptance case A10 of the {lit}`HAVING` rule of ADR 0027: {lit}`HAVING count(*) > 1` keeps exactly
the groups of more than one row, over every database with the catalog of {lit}`orders`. The
witness and the contrasts on one database are in {lit}`SelectHavingWitness`. -/

namespace SelectHavingCases
open Belay.Sqlite
open Belay.Sqlite.Model hiding Database
open SelectGroupCases

/-- The query of a grouping column with a count condition: the rows of the table at catalog position 0
grouped by the column at the index under the collation, the column's cell and {lit}`count(*)` of each group whose
count is more than the threshold. -/
def havingQuery (index : Nat) (collation : Collation) (names : List String) (threshold : Int) :
    Resolved.Query :=
  { sources := [.first 0], filter := none, aggregate := true, groupBy := [(.column index, collation)],
    columns := [.scalar (.column index), .aggregate .countRows], names, orderBy := [], offset := 0, limit := none,
    aggregates := [.countRows], having := some (.compare .gt none (.aggregateValue 0) (.literal (.integer threshold))) }

/-- The A10 result of a grouping by a key that keeps the groups of more than {lit}`threshold` rows,
over the rows {lit}`rows`: there are groups {lit}`all`, a partition of the rows by the key
({name}`KeyPartition`), and some choice {lit}`pick` of one row of each group, such that the result
is a permutation of the key of the picked row and the number of rows of each group of {lit}`all`
that has more than {lit}`threshold` rows, in the order of {lit}`all`. A group of at most
{lit}`threshold` rows gives no row. -/
def KeptCounts (key : List Value → Value) (collation : Collation) (threshold : Int) (rows result : List (List Value)) :
    Prop :=
  ∃ all : List (List (List Value)), KeyPartition key collation rows all ∧
    ∃ pick : List (List Value) → List Value, (∀ group ∈ all, pick group ∈ group) ∧
      result.Perm (all.filterMap fun group => if threshold < group.length then
        some [key (pick group), .integer group.length] else none)

/-- Having choice of A10 for every column: for every index of a grouping column, collation,
names, threshold, rows and certificate that is valid for {name}`havingQuery` over the rows in the
context without parameters, some choice {lit}`pick` of a row of each group by the column
({name}`Resolved.groups`) is in the group, and for each group the row that {lit}`HAVING` keeps,
or no row, is the column's cell of the chosen row with the count when the group has more than
{lit}`threshold` rows, else no row. Proof sketch: the condition reads the count
({name}`countCondition_truthy`, {name}`countRows_call`), the count column is the size of the
group ({name}`countRows_columnCall`), and the cell reads a row of the group
({name}`columnRow_mem`). -/
theorem keptChoice (index : Nat) (collation : Collation) (names : List String) (threshold : Int)
    {rows : List (List Value)} (certificate : Resolved.BlockCertificate)
    (valid : certificate.Valid (Resolved.EvalContext.bound [])
      (havingQuery index collation names threshold) rows) :
    ∃ pick : List (List Value) → List Value, (∀ group ∈ Resolved.groups
        (Resolved.EvalContext.bound []) [(.column index, collation)] rows, pick group ∈ group) ∧
      ∀ group, (if (havingQuery index collation names threshold).keepsGroup
          (Resolved.EvalContext.bound []) group (certificate.group group) then
        some ((havingQuery index collation names threshold).groupRecord
          (Resolved.EvalContext.bound []) group (certificate.group group)).1 else none) =
        if threshold < group.length then
          some [(pick group).getD index .null, .integer group.length] else none := by
  refine ⟨fun group => (certificate.group group).columnRow 0
    ((havingQuery index collation names threshold).groupRow (Resolved.EvalContext.bound []) group),
    fun group member => columnRow_mem valid group 0 (Resolved.Query.groupRow_mem _ _
      ((keyPartition_groups _ collation rows).ne_nil member)), fun group => ?_⟩
  have keeps : (havingQuery index collation names threshold).keepsGroup
      (Resolved.EvalContext.bound []) group (certificate.group group) =
      decide (threshold < group.length) := by
    simp only [Resolved.Query.keepsGroup, havingQuery, Option.all_some]
    exact countCondition_truthy _ _ group.length threshold
      (by simp [Resolved.Query.groupContext, countRows_call valid])
  rw [keeps]
  by_cases above : threshold < group.length
  · simp [above, Resolved.Query.groupRecord, havingQuery, countRows_columnCall valid]
    rfl
  · simp [above]

/-- Having rule of A10 for every column, over the meaning: for every index of a grouping column,
collation, names, threshold, rows, result that the meaning of {name}`havingQuery` permits on the
bag of the rows in the context without parameters ({name}`Resolved.Query.meaningOn`), and list
{lit}`L` that the result permits ({name}`Bags.Ranked.arrange`), {lit}`L` is {name}`KeptCounts` of
the column's cell. Proof sketch: {name}`groupedLists_of_meaning` and {name}`keptChoice`, with the
partition of the groups ({name}`keyPartition_groups`). -/
theorem keptCounts_of_meaning (index : Nat) (collation : Collation) (names : List String)
    (threshold : Int) {rows L : List (List Value)} {result : Bags.Ranked (List Value)}
    (permitted : (havingQuery index collation names threshold).meaningOn
      (Resolved.EvalContext.bound []) (Bags.Bag.ofList rows) result)
    (arranged : result.arrange L) :
    KeptCounts (·.getD index .null) collation threshold rows L := by
  obtain ⟨certificate, valid, perm⟩ :=
    groupedLists_of_meaning rfl rfl rfl rfl rfl rfl rfl rfl permitted arranged
  obtain ⟨pick, picked, same⟩ := keptChoice index collation names threshold certificate valid
  simp only [same] at perm
  exact ⟨_, keyPartition_groups (.column index) collation rows, pick, picked, perm⟩

/-- The A10 query: the customers with more than one order and their numbers of orders. -/
def repeatCustomers : Script := sql r"SELECT customer, count(*) FROM orders GROUP BY customer HAVING count(*) > 1"

/-- The A10 query has one statement. -/
theorem repeatCustomers_one : repeatCustomers.statements.length = 1 := rfl

/-- A10 with the catalog fact: for every database with the catalog of {name}`orders` and every
environment, the program {name}`query` of {name}`repeatCustomers`, run at the initial context,
ends with a list of rows, and each list of rows that SQLite may give for it is
{name}`KeptCounts` of the customer cell under {lit}`NOCASE` with the threshold 1 over the stored
rows of {lit}`orders` ({name}`ordersRows`): exactly the groups of more than one order give a row.
The model lists the results on some databases and gives a permitted result on others; the claim
covers both. Proof sketch: for the catalog the statement resolves to {name}`havingQuery` of the
customer column, which is calm; {name}`Sql.check_query_ready_catalog` and
{name}`keptCounts_of_meaning`. -/
theorem repeat_customers (db : Database) (env : Env) (schema : db.HasCatalog orders) :
    (query repeatCustomers repeatCustomers_one).check (fun result _ => ∃ rows, result = .ok rows ∧
      KeptCounts (·.getD 1 .null) .nocase 1 (ordersRows db) rows)
      (ExecutionContext.initial db env) := by
  refine Sql.check_query_ready_catalog
    (selected := havingQuery 1 .nocase ["customer", "count(*)"] 1) (position := 0) (shape := ordersShape) rfl rfl rfl schema rfl rfl (by decide +kernel)
    (by unfold Resolved.Statement.Calm; decide) rfl rfl rfl
    (Resolved.Query.overflowOutcome_of_sumFree rfl _)
    fun _ meaning list arranged _ _ => ⟨list, rfl, ?_⟩
  rw [orders_scan db schema] at meaning
  exact keptCounts_of_meaning _ _ _ _ meaning arranged

#print axioms countCondition_truthy
#print axioms keptChoice
#print axioms keptCounts_of_meaning
#print axioms repeat_customers

end SelectHavingCases
