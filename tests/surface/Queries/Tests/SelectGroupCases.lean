import SelectGroupMeaning

set_option doc.verso true
set_option sql.check false
set_option maxRecDepth 8192

/-! Acceptance cases of the group rules of ADR 0027: A07, {lit}`GROUP BY` with a column term and with an
expression term over every database with the catalog of {lit}`orders`, with a witness and the contrasts
of collated keys and of a grouping key that can fail. -/

namespace SelectGroupCases
open Belay.Sqlite
open Belay.Sqlite.Model hiding Database

/-- The A07 result of a grouping by a key with the count of each group, most rows first, over the
rows {lit}`rows`: there are groups {lit}`found`, in the order of the result, such that
- they are a partition of the rows by the key ({name}`KeyPartition`);
- some choice {lit}`pick` of one row of each group gives the result: for each group, the key of its
  row and the number of its rows;
- no group has fewer rows than a later group.

The row of a group that {lit}`pick` chooses is the model's choice ({name}`Resolved.Query.groupRow`).
Under a collation the keys of the rows of a group can differ as values; native SQLite can read
another row where its plan decides (issue #309). -/
def KeyCounts (key : List Value → Value) (collation : Collation) (rows result : List (List Value)) : Prop :=
  ∃ found : List (List (List Value)), KeyPartition key collation rows found ∧
    (∃ pick : List (List Value) → List Value, (∀ group ∈ found, pick group ∈ group) ∧
      result = found.map fun group => [key (pick group), .integer group.length]) ∧
    found.Pairwise fun earlier later => later.length ≤ earlier.length

/-- The meaning form of {name}`KeyCounts`: for every grouping term, collation, names, rows,
result that the meaning of the count query permits and list {lit}`L` that the result permits,
{lit}`L` is {name}`KeyCounts` of the term's value. Proof sketch: {name}`countLists_of_meaning`
and the partition of the groups ({name}`keyPartition_groups`). -/
theorem keyCounts_of_meaning (term : Resolved.Expr) (collation : Collation) (names : List String)
    {rows L : List (List Value)} {result : Bags.Ranked (List Value)}
    (permitted : (countQuery term collation names).meaningOn (Resolved.EvalContext.bound [])
      (Bags.Bag.ofList rows) result)
    (arranged : result.arrange L) :
    KeyCounts (term.eval (Resolved.EvalContext.bound [])) collation rows L := by
  obtain ⟨moved, perm, chosen, sorted⟩ :=
    countLists_of_meaning term collation names permitted arranged
  exact ⟨moved, (keyPartition_groups term collation rows).perm perm, chosen, sorted⟩

/-- The A07 query with a column term: the number of orders of each customer, most orders first. -/
def byCustomer : Script := sql r"SELECT customer, count(*) FROM orders GROUP BY customer ORDER BY 2 DESC"

/-- The A07 query with a column term has one statement. -/
theorem byCustomer_one : byCustomer.statements.length = 1 := rfl

/-- A07 with a column term: for every database with the catalog of {name}`orders` and every
environment, the program {name}`query` of {name}`byCustomer`, run at the initial context, ends with
a list of rows, and each list of rows that SQLite may give for it is {name}`KeyCounts` of the
customer cell under {lit}`NOCASE` over the stored rows of {lit}`orders` ({name}`ordersRows`). The
table can have any rows, also none: then there is no group and the result is empty. The model
lists the results on some databases and gives a permitted result on others, for example when two
customer cells of one group differ; the claim covers both. Proof sketch: for the catalog the
statement resolves to {name}`countQuery` of the column, which is calm;
{name}`Sql.check_query_ready_catalog` reduces the claim to the meaning of the query over the scan,
and {name}`keyCounts_of_meaning` gives it. -/
theorem customer_counts (db : Database) (env : Env) (schema : db.HasCatalog orders) :
    (query byCustomer byCustomer_one).check (fun result _ => ∃ rows, result = .ok rows ∧
      KeyCounts (·.getD 1 .null) .nocase (ordersRows db) rows)
      (ExecutionContext.initial db env) := by
  refine Sql.check_query_ready_catalog (selected := countQuery (.column 1) .nocase
    ["customer", "count(*)"]) (position := 0) (shape := ordersShape) rfl rfl rfl schema
    rfl rfl (by decide +kernel) (by unfold Resolved.Statement.Calm; decide) rfl rfl
    rfl (countQuery_noOverflow _ _ _ _) fun _ meaning list arranged _ _ => ⟨list, rfl, ?_⟩
  rw [orders_scan db schema] at meaning
  exact keyCounts_of_meaning _ _ _ meaning arranged

/-- The A07 query with an expression term: the number of orders above 5 and of the others, the larger
number first. -/
def byLarge : Script := sql r"SELECT amount > 5, count(*) FROM orders GROUP BY amount > 5 ORDER BY 2 DESC"

/-- The A07 query with an expression term has one statement. -/
theorem byLarge_one : byLarge.statements.length = 1 := rfl

/-- The term {lit}`amount > 5` of {name}`byLarge`, with the integer affinity of the column. -/
def largeTerm : Resolved.Expr := .compare .gt (some .integer) (.column 2) (.literal (.integer 5))

/-- A07 with an expression term: for every database with the catalog of {name}`orders` and every
environment, the program {name}`query` of {name}`byLarge`, run at the initial context, ends with a
list of rows, and each list of rows that SQLite may give for it is {name}`KeyCounts` of the value
of {lit}`amount > 5` ({name}`largeTerm`) over the stored rows. Proof sketch: as
{name}`customer_counts`, with the count query of the expression. -/
theorem large_counts (db : Database) (env : Env) (schema : db.HasCatalog orders) :
    (query byLarge byLarge_one).check (fun result _ => ∃ rows, result = .ok rows ∧
      KeyCounts (largeTerm.eval (Resolved.EvalContext.bound [])) .binary (ordersRows db) rows)
      (ExecutionContext.initial db env) := by
  refine Sql.check_query_ready_catalog (selected := countQuery largeTerm .binary
    ["amount > 5", "count(*)"]) (position := 0) (shape := ordersShape) rfl rfl rfl schema
    rfl rfl (by decide +kernel) (by unfold Resolved.Statement.Calm; decide) rfl rfl
    rfl (countQuery_noOverflow _ _ _ _) fun _ meaning list arranged _ _ => ⟨list, rfl, ?_⟩
  rw [orders_scan db schema] at meaning
  exact keyCounts_of_meaning _ _ _ meaning arranged

/-- A07 witness: {name}`mixed` has the catalog of {name}`orders`, and for every environment:
- each list of rows that SQLite may give for {name}`byCustomer`, run at the initial context, is the
  customer of the two orders of {lit}`acme` with the count 2, then {lit}`zeta` with the count 1;
  the customer cell is {lit}`'acme'` or {lit}`'ACME'`, as SQLite may read either row of the group;
- {name}`byLarge` returns the two values of {lit}`amount > 5` with 2 and 1 orders, in this order
  ({name}`orderedResult`).

The counts differ, so {lit}`ORDER BY 2 DESC` fixes the order of the rows. Proof sketch: each
list is one of {name}`countCandidates` ({name}`countList_mem_candidates`), and the kernel checks
the candidates. -/
theorem counts_witness (env : Env) :
    mixed.HasCatalog orders ∧
      (query byCustomer byCustomer_one).check (fun result _ =>
        result = .ok [[.text [97, 99, 109, 101], .integer 2],
          [.text [122, 101, 116, 97], .integer 1]] ∨
        result = .ok [[.text [65, 67, 77, 69], .integer 2],
          [.text [122, 101, 116, 97], .integer 1]])
        (ExecutionContext.initial mixed env) ∧
      (mixed.run (query byLarge byLarge_one)).returnsResult
        (· = orderedResult [[.integer 1, .integer 2], [.integer 0, .integer 1]]) := by
  have schema : mixed.HasCatalog orders := by decide +kernel
  refine ⟨schema, ?_, by decide +kernel⟩
  refine Sql.check_query_ready_catalog (selected := countQuery (.column 1) .nocase
    ["customer", "count(*)"]) (position := 0) (shape := ordersShape) rfl rfl rfl schema
    rfl rfl (by decide +kernel) (by unfold Resolved.Statement.Calm; decide) rfl rfl
    rfl (countQuery_noOverflow _ _ _ _) fun _ meaning list arranged _ _ => ?_
  have candidates : ∀ found ∈ countCandidates (.column 1) .nocase (mixed.scanAt 0),
      found = [[.text [97, 99, 109, 101], .integer 2], [.text [122, 101, 116, 97], .integer 1]] ∨
      found = [[.text [65, 67, 77, 69], .integer 2], [.text [122, 101, 116, 97], .integer 1]] := by
    decide +kernel
  simpa using candidates list (countList_mem_candidates _ _ _ meaning arranged)

/-- A07 contrast: collated key equality does not make equal values. The first two stored rows of
{name}`mixed` have the same customer under {lit}`NOCASE`, so they are in one group, but their
customer cells differ. -/
theorem collated_contrast :
    SameKey (·.getD 1 .null) .nocase ((ordersRows mixed).getD 0 []) ((ordersRows mixed).getD 1 []) ∧
      ((ordersRows mixed).getD 0 []).getD 1 .null ≠ ((ordersRows mixed).getD 1 []).getD 1 .null := by
  unfold SameKey
  decide +kernel

/-- A query whose grouping term can fail: {lit}`abs` of the least 64-bit integer has no 64-bit
integer. -/
def byAbsolute : Script := sql r"SELECT count(*) FROM orders GROUP BY abs(amount)"

/-- The fallible-key query has one statement. -/
theorem byAbsolute_one : byAbsolute.statements.length = 1 := rfl

/-- An order whose amount is the least 64-bit integer. -/
def extreme : Database := db! r"
  CREATE TABLE orders (id INTEGER PRIMARY KEY, customer TEXT NOT NULL COLLATE NOCASE, amount INTEGER NOT NULL);
  INSERT INTO orders VALUES (1, 'acme', -9223372036854775808);"

/-- A07 contrast: a grouping key that can fail is a fault obligation. The run of {name}`byAbsolute`
over {name}`extreme` returns neither a result nor an error: the model does not describe the step, so
no claim about its groups holds there. -/
theorem fallible_key_contrast :
    extreme.HasCatalog orders ∧ ¬ (extreme.run (query byAbsolute byAbsolute_one)).returnsResult (fun _ => True) ∧
      ¬ (extreme.run (query byAbsolute byAbsolute_one)).returnsError (fun _ => True) :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩

#print axioms keyCounts_of_meaning
#print axioms customer_counts
#print axioms large_counts
#print axioms counts_witness
#print axioms collated_contrast
#print axioms fallible_key_contrast

end SelectGroupCases
