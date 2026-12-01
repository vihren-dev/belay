import SelectCountCases

set_option doc.verso true
set_option sql.check false
set_option maxRecDepth 8192

/-! Acceptance case A09 for {lit}`min` and {lit}`group_concat` (ADR 0027), over every database with
the catalog of {lit}`orders`: {lit}`min(amount)` is NULL exactly for a table without a row, and
otherwise the amount of a stored row that is at most every amount under the modeled comparison of
the column's collation; {lit}`group_concat(customer)` joins the customers with commas, in an order
of the rows that SQLite does not promise. -/

namespace SelectExtremumCases
open Belay.Sqlite
open Belay.Sqlite.Model hiding Database
open SelectGroupCases SelectCountCases

/-- For every database with the catalog of {name}`orders`, the columns {lit}`customer` (1) and
{lit}`amount` (2) are not NULL on any row of the scan. Proof sketch: each scan row is a stored row
({name}`mem_sourceRows_iff`) as wide as the table, and the validity of the database
({name}`Database.notNull`) gives the NOT NULL cells. -/
theorem ordersRows_notNull (db : Database) (schema : db.HasCatalog orders) {index : Nat} (column : index = 1 ∨ index = 2) :
    ∀ row ∈ ordersRows db, (cell index row).isNull = false := by
  have bound : index < ordersShape.columns.length := by rcases column with rfl | rfl <;> decide +kernel
  have constrained : ∀ inside : index < ordersShape.columns.length, (ordersShape.columns[index]'inside).notNull = true := by
    rcases column with rfl | rfl <;> decide +kernel
  have present := Database.table_of_findTable db.raw _ _ _ (orders_found db schema)
  intro row inRows
  obtain ⟨stored, storedIn, rfl⟩ := (mem_sourceRows_iff _ row).mp inRows
  have wide := db.valid.admitted.rowsWide 0 _ present stored storedIn
  have inside : index < stored.values.length := wide ▸ bound
  have notNull := db.notNull 0 _ present stored storedIn index (ordersShape.columns[index]'bound) _
    (by simp) (List.getElem?_eq_getElem inside) (constrained bound)
  simp [Resolved.Expr.eval_column, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem inside, Value.isNull]
  cases h : stored.values[index] <;> simp_all

/-- The A09 query of the least amount. -/
def minAmount : Script := sql r"SELECT min(amount) FROM orders"

/-- The query of the least amount has one statement. -/
theorem minAmount_one : minAmount.statements.length = 1 := rfl

/-- The query to which {name}`minAmount` resolves: {name}`ungroupedQuery` of the {lit}`min` call,
which is also the call that decides the row of the group. -/
def minQuery : Resolved.Query :=
  { ungroupedQuery [.aggregate (.min (.column 2) .binary)] ["min(amount)"] with deciding := some (.min (.column 2) .binary) }

/-- A09 for {lit}`min`: for every database with the catalog of {name}`orders` and every environment,
the program {name}`query` of {name}`minAmount`, run at the initial context, ends with a list of
rows, and each list of rows that SQLite may give for it is one row of one value {lit}`least`, where

* {lit}`least` is NULL exactly when the table has no row, and
* when the table has a row, {lit}`least` is the amount of a row of the scan, and it is at most the
  amount of every row under the comparison of {lit}`BINARY`, the collation of the column.

Proof sketch: for the catalog the statement resolves to {name}`minQuery`;
{name}`Sql.check_query_ready_catalog` and {name}`Resolved.Query.arrange_meaningOn_ungrouped` give
the one row with a valid choice of the call, and {name}`min_of_valid` with
{name}`ordersRows_notNull` its value. -/
theorem min_amount (db : Database) (env : Env) (schema : db.HasCatalog orders) :
    (query minAmount minAmount_one).check (fun result _ => ∃ rows, result = .ok rows ∧
      ∃ least, rows = [[least]] ∧ (least = .null ↔ ordersRows db = []) ∧
      (ordersRows db ≠ [] → (∃ row ∈ ordersRows db, cell 2 row = least) ∧
        ∀ row ∈ ordersRows db, (Collation.binary.compare least (cell 2 row)).isLE))
      (ExecutionContext.initial db env) := by
  refine Sql.check_query_ready_catalog (selected := minQuery) (position := 0)
    (shape := ordersShape) rfl rfl rfl schema rfl rfl (by decide +kernel)
    (by unfold Resolved.Statement.Calm; decide) rfl rfl rfl
    (Resolved.Query.overflowOutcome_of_sumFree rfl _) fun _ meaning list arranged _ _ => ?_
  rw [orders_scan db schema] at meaning
  obtain ⟨choice, valid, rfl⟩ :=
    Resolved.Query.arrange_meaningOn_ungrouped rfl rfl rfl rfl rfl rfl rfl meaning arranged
  rw [Resolved.filtered_of_filter_none _ rfl] at valid ⊢
  have notNull := ordersRows_notNull db schema (index := 2) (.inr rfl)
  obtain ⟨nullIff, spec⟩ := min_of_valid (columnCall_valid valid (index := 0) rfl)
  refine ⟨_, rfl, (Resolved.Aggregate.min (.column 2) .binary).eval (Resolved.EvalContext.bound [])
    (ordersRows db) (choice.columnCall 0), rfl, ?_⟩
  generalize (Resolved.Aggregate.min (.column 2) .binary).eval _ _ _ = least at nullIff spec ⊢
  generalize ordersRows db = rows at notNull nullIff spec ⊢
  have present : rows ≠ [] → least.isNull = false := fun nonempty => by
    obtain ⟨row, rest, rfl⟩ := List.exists_cons_of_ne_nil nonempty
    cases isNull : least.isNull
    · rfl
    · exact absurd (nullIff.mp isNull _ (List.mem_map_of_mem List.mem_cons_self))
        (by simp [notNull row List.mem_cons_self])
  refine ⟨⟨fun null => ?_, fun empty => ?_⟩, fun nonempty => ?_⟩
  · cases rows with
    | nil => rfl
    | cons row rest => exact absurd (present (List.cons_ne_nil _ _)) (by simp [null, Value.isNull])
  · have := nullIff.mpr (by simp [empty])
    cases least <;> simp_all [Value.isNull]
  · obtain ⟨member, least⟩ := spec (present nonempty)
    obtain ⟨row, inRows, same⟩ := List.mem_map.mp member
    exact ⟨⟨row, inRows, same⟩, fun other inRows =>
      least _ (List.mem_map_of_mem inRows) (notNull other inRows)⟩

/-- The A09 query of the customers of the orders, joined with commas. -/
def joinedCustomers : Script := sql r"SELECT group_concat(customer) FROM orders"

/-- The query of the joined customers has one statement. -/
theorem joinedCustomers_one : joinedCustomers.statements.length = 1 := rfl

/-- A09 for {lit}`group_concat`: for every database with the catalog of {name}`orders` and every
environment, the program {name}`query` of {name}`joinedCustomers`, run at the initial context,
ends with a list of rows, and each list of rows that SQLite may give for it is one row of one
value, for some order {lit}`arranged` of the rows of the scan ({name}`List.Perm`):

* NULL when the table has no row;
* when {lit}`arranged` is a first row and later rows, the TEXT of the first row's customer
  ({name}`Resolved.concatText`) followed, for each later row in the order of {lit}`arranged`, by a
  comma (byte 44) and the row's customer.

SQLite does not promise the order in which {lit}`group_concat` reads the rows. Proof sketch: as
{name}`min_amount`; the choice of the call reads a permutation of the rows
({name}`columnCall_eval_of_nulls`), and {name}`Resolved.Aggregate.eval_groupConcat_of_notNull`
with {name}`ordersRows_notNull` gives the text. -/
theorem joined_customers (db : Database) (env : Env) (schema : db.HasCatalog orders) :
    (query joinedCustomers joinedCustomers_one).check (fun result _ => ∃ rows, result = .ok rows ∧
      ∃ arranged : List (List Value), arranged.Perm (ordersRows db) ∧
        rows = [[match arranged with
          | [] => .null
          | first :: rest => .text (Resolved.concatText (cell 1 first) ++
              (rest.map fun row => 44 :: Resolved.concatText (cell 1 row)).flatten)]])
      (ExecutionContext.initial db env) := by
  refine Sql.check_query_ready_catalog
    (selected := ungroupedQuery [.aggregate (.groupConcat (.column 1) none)]
      ["group_concat(customer)"])
    (position := 0) (shape := ordersShape) rfl rfl rfl schema rfl rfl (by decide +kernel)
    (by unfold Resolved.Statement.Calm; decide) rfl rfl rfl
    (Resolved.Query.overflowOutcome_of_sumFree rfl _) fun _ meaning list arranged _ _ => ?_
  rw [orders_scan db schema] at meaning
  obtain ⟨choice, valid, rfl⟩ :=
    Resolved.Query.arrange_meaningOn_ungrouped rfl rfl rfl rfl rfl rfl rfl meaning arranged
  rw [Resolved.filtered_of_filter_none _ rfl] at valid ⊢
  have notNull := ordersRows_notNull db schema (index := 1) (.inl rfl)
  obtain ⟨order, perm, value⟩ := columnCall_eval_of_nulls valid (index := 0)
    (call := .groupConcat (.column 1) none) rfl fun _ _ which => by
      rcases which with h | h <;> cases h
  refine ⟨_, rfl, order, perm, ?_⟩
  change [[(Resolved.Aggregate.groupConcat (.column 1) none).eval (Resolved.EvalContext.bound [])
    (ordersRows db) (choice.columnCall 0)]] = _
  rw [value]
  cases order with
  | nil => rfl
  | cons first rest =>
    rw [Resolved.Aggregate.eval_groupConcat_of_notNull _ _ first rest
      fun row member => notNull row (perm.mem_iff.mp member)]

#print axioms ordersRows_notNull
#print axioms min_amount
#print axioms joined_customers

end SelectExtremumCases
