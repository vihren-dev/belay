import SelectCountCases

set_option doc.verso true
set_option sql.check false
set_option maxRecDepth 8192

/-! Acceptance case A09 for {lit}`min` and {lit}`group_concat` (ADR 0027), over every database
with the catalog of {lit}`orders`: {lit}`min(amount)` is NULL exactly for a table without a row,
and otherwise the amount of a stored row that is at most every amount under the modeled comparison
of the column's collation; {lit}`group_concat(customer)` joins the customers with commas, in an
order of the rows that SQLite does not promise. -/

namespace SelectExtremumCases
open Belay.Sqlite
open Belay.Sqlite.Model hiding Database
open SelectGroupCases SelectCountCases

/-- The A09 query of the least amount. -/
def minAmount : Script := sql r"SELECT min(amount) FROM orders"

/-- A09 for {lit}`min`: for every database with the catalog of {name}`orders` and every
environment, the program {name}`query` of {name}`minAmount`, run at the initial context, ends with
a list of rows, and each list of rows that SQLite may give for it is one row of one value
{lit}`least`, where

* {lit}`least` is NULL exactly when the table has no row, and
* when the table has a row, {lit}`least` is the amount of a row of the scan, and it is at most the
  amount of every row under the comparison of {lit}`BINARY`, the collation of the column.

Proof sketch: the catalog fixes the MIN query. {name}`Run.query_returns_ready_catalog` and
{name}`Resolved.Query.arrange_meaningOn_ungrouped` give the one row with a valid choice of the
call, and {name}`min_class` with {name}`ordersRows_notNull` its value. -/
theorem min_amount (db : Database) (env : Env) (schema : db.HasCatalog orders) :
    (db.run (query minAmount) env).returnsLists fun rows =>
      ∃ least, rows = [[least]] ∧ (least = .null ↔ ordersRows db = []) ∧
        (ordersRows db ≠ [] → (∃ row ∈ ordersRows db, cell 2 row = least) ∧
          ∀ row ∈ ordersRows db, (Collation.binary.compare least (cell 2 row)).isLE) := by
  refine Run.query_returns_ready_catalog (schema := schema)
    (each := fun meant meaning list arranged => ?_)
  rw [Bags.Ranked.arrange_canon] at arranged
  rw [orders_scan db schema] at meaning
  obtain ⟨choice, valid, rfl⟩ :=
    Resolved.Query.arrange_meaningOn_ungrouped rfl rfl rfl rfl rfl rfl rfl meaning arranged
  rw [Resolved.filtered_of_filter_none _ rfl] at valid ⊢
  have notNull := ordersRows_notNull db schema (index := 2) (.inr rfl)
  have least := (Resolved.inExtremumClass_iff ..).mp
    (min_class (columnCall_valid valid (index := 0) (call := .min (.column 2) .binary) rfl))
  refine ⟨(Resolved.Aggregate.min (.column 2) .binary).eval (.bound []) _ _, rfl, ?_⟩
  simp only [Resolved.extremumClass, Bags.Bag.mem_ofList, List.mem_map] at least
  rcases least with ⟨null, allNull⟩ | ⟨member, present, below⟩
  · have empty := List.eq_nil_iff_forall_not_mem.mpr fun row h =>
      Bool.noConfusion ((allNull _ ⟨row, h, rfl⟩).symm.trans (notNull row h))
    rw [null]
    simp [empty]
  · have notEmpty : ordersRows db ≠ [] := by
      obtain ⟨row, h, _⟩ := member
      exact List.ne_nil_of_mem h
    refine ⟨iff_of_false (fun h => Bool.noConfusion (h ▸ present)) notEmpty,
      fun _ => ⟨member, fun r h => (below _ ⟨r, h, rfl⟩).resolve_left (by simp [notNull r h])⟩⟩

/-- The A09 query of the customers of the orders, joined with commas. -/
def joinedCustomers : Script := sql r"SELECT group_concat(customer) FROM orders"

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
({name}`Resolved.CallChoice.arrange_perm`), and
{name}`Resolved.Aggregate.eval_groupConcat_of_notNull` with {name}`ordersRows_notNull` gives the
text. -/
theorem joined_customers (db : Database) (env : Env) (schema : db.HasCatalog orders) :
    (db.run (query joinedCustomers) env).returnsLists fun rows =>
      ∃ arranged : List (List Value), arranged.Perm (ordersRows db) ∧
        rows = [[match arranged with
          | [] => .null
          | first :: rest => .text (Resolved.concatText (cell 1 first) ++
              (rest.map fun row => 44 :: Resolved.concatText (cell 1 row)).flatten)]] := by
  refine Run.query_returns_ready_catalog (schema := schema)
    (each := fun _ meaning list arranged => ?_)
  rw [Bags.Ranked.arrange_canon] at arranged
  rw [orders_scan db schema] at meaning
  obtain ⟨choice, valid, rfl⟩ :=
    Resolved.Query.arrange_meaningOn_ungrouped rfl rfl rfl rfl rfl rfl rfl meaning arranged
  rw [Resolved.filtered_of_filter_none _ rfl] at valid ⊢
  have notNull := ordersRows_notNull db schema (index := 1) (.inl rfl)
  have call := columnCall_valid valid (index := 0) (call := .groupConcat (.column 1) none) rfl
  have perm := Resolved.CallChoice.arrange_perm ((Resolved.CallChoice.valid_iff ..).mpr call)
  refine ⟨_, perm, ?_⟩
  change [[(Resolved.Aggregate.groupConcat (.column 1) none).eval (.bound [])
    ((choice.columnCall 0).arrange (ordersRows db))]] = _
  generalize (choice.columnCall 0).arrange (ordersRows db) = order at perm ⊢
  cases order with
  | nil => rfl
  | cons first rest =>
    rw [Resolved.Aggregate.eval_groupConcat_of_notNull _ _ first rest
      fun row member => notNull row (perm.mem_iff.mp member)]

#print axioms ordersRows_notNull
#print axioms min_amount
#print axioms joined_customers

end SelectExtremumCases
